import DensePrimeAntipodalDistanceTwo
import DensePrimeAdjacentOpposite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! The odd-base one-antipodal case when the opposite projected gap is
a unit. The direct gap-one and gap-two lifts suffice, with no CRT path. -/
namespace DensePrime.OddAntipodalUnits

open DensePrime.TwoHoleTransport DensePrime.PathSlots

private theorem adjacent_rainbow {h : Nat} (hpos : 2 ≤ h) : Rainbow h 0 h 0 1 := by
  obtain ⟨f,hf,hcolour⟩ := DensePrime.AdjacentOpposite.opposite_adjacent_rainbow hpos
  let R := {u // DensePrime.AdjacentOpposite.Row h u}
  let r : R → Nat := Subtype.val
  let col : R → Nat := fun x => (f x).val
  apply rainbow_of_index r col Subtype.val_injective
    (fun _ _ h => hf.1 (Subtype.ext h)) ?_ ?_ hcolour
  · intro x
    constructor
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
    · rintro ⟨u,rfl⟩
      exact u.property
  · intro x
    constructor
    · rintro ⟨h₀,h₁,h₂⟩
      obtain ⟨j,hj⟩ := hf.2 ⟨x,by show 2 ≤ x ∧ x<2*h; omega⟩
      exact ⟨j,congrArg Subtype.val hj⟩
    · rintro ⟨j,rfl⟩
      have hp := (f j).property
      change 2 ≤ (f j).val ∧ (f j).val<2*h at hp
      change (f j).val<2*h ∧ (f j).val≠0 ∧ (f j).val≠1
      exact ⟨hp.2,by omega,by omega⟩

private def stretch {n : Nat} (z : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun a := a*(z:ZMod n)
  invFun a := a*(↑z⁻¹:ZMod n)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]

private theorem adjacent_scaled {h : Nat} (hh : 3 ≤ h) (z : (ZMod (2*h))ˣ)
    (hz : (h:ZMod (2*h))*(z:ZMod (2*h))=h) :
    Matching (·+·) (0 : ZMod (2*h)) (h : ZMod (2*h)) 0 (z:ZMod (2*h)) := by
  have hm := residue_matching (h:=h) (a:=0) (b:=h) (d:=0) (e:=1)
    (by omega) (by omega) (by omega) (by omega) (adjacent_rainbow (by omega))
  let e := stretch z
  have hCompat (x y : ZMod (2*h)) : e (x+y)=e x+e y := by
    change (x+y)*(z:ZMod (2*h))=x*(z:ZMod (2*h))+y*(z:ZMod (2*h))
    exact add_mul _ _ _
  have ht := transport e e e e.injective hCompat hm
  simpa [e,stretch,hz] using ht

private theorem odd_preserves_antipodal {h t : Nat} (ht : t%2=1) :
    (h:ZMod (2*h))*(t:ZMod (2*h))=h := by
  have h0 : (2:ZMod (2*h))*(h:ZMod (2*h))=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*h)
  have he : t=2*(t/2)+1 := by omega
  have hf := congrArg (fun n : Nat => (n:ZMod (2*h))) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at hf
  rw [hf,mul_add,mul_one,← mul_assoc,mul_comm (h:ZMod (2*h)) 2,h0,zero_mul,zero_add]

private theorem odd_unit {h t : Nat} (ht : t%2=1) (hcop : t.Coprime h) :
    t.Coprime (2*h) :=
  Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_two_right.mpr ⟨t/2,by omega⟩,hcop⟩

/-- For odd h the two possible lifts of any projected unit column gap
are handled by the original gap-one formula or the new gap-two switch. -/
theorem odd_antipodal_unit_gap {h c : Nat} (hh : 3 ≤ h) (hodd : h%2=1)
    (hcop : c.Coprime h) :
    Matching (·+·) (0 : ZMod (2*h)) (h : ZMod (2*h)) 0 (c:ZMod (2*h)) := by
  by_cases he : c%2=1
  · let z : (ZMod (2*h))ˣ := ZMod.unitOfCoprime c (odd_unit he hcop)
    exact adjacent_scaled hh z (odd_preserves_antipodal he)
  · let d := c/2
    have hcd : c=2*d := by dsimp [d]; omega
    have hdc : d.Coprime h := Nat.Coprime.of_dvd_left ⟨2,by omega⟩ hcop
    let t := if d%2=1 then d else d+h
    have ht₂ : t%2=1 := by dsimp [t]; split <;> omega
    have htc : t.Coprime h := by
      by_cases he : d%2=1
      · simpa only [t,if_pos he] using hdc
      · simpa only [t,if_neg he] using
          (Nat.coprime_add_self_left.mpr hdc : (d+h).Coprime h)
    let z : (ZMod (2*h))ˣ := ZMod.unitOfCoprime t (odd_unit ht₂ htc)
    have ht : (2*(z:ZMod (2*h)))=(c:ZMod (2*h)) := by
      change (2:ZMod (2*h))*(t:ZMod (2*h))=c
      have hN : ((2*t:Nat):ZMod (2*h))=(c:ZMod (2*h)) := by
        dsimp [t]
        split
        · rw [← hcd]
        · rw [show 2*(d+h)=c+2*h by omega,Nat.cast_add,ZMod.natCast_self,add_zero]
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using hN
    have hm := DensePrime.AntipodalDistanceTwo.antipodal_gap_two_scaled hh z
      (odd_preserves_antipodal ht₂)
    rwa [ht] at hm

#print axioms odd_antipodal_unit_gap

end DensePrime.OddAntipodalUnits
