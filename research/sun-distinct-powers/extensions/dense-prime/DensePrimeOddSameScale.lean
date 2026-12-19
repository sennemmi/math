import DensePrimeOddAntipodalUnits
import Mathlib.Tactic.LinearCombination

/-! Reduce a coprime equal projected gap on the two sides to (h+1)/2.
The four normalized matches are explicit inputs, to be supplied by
the direct cyclic construction. -/

namespace DensePrime.OddSameScale

open DensePrime.TwoHoleTransport

private def stretch {n : Nat} (z : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun a := a*(z:ZMod n)
  invFun a := a*(↑z⁻¹:ZMod n)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]

private theorem double_h (h : ℕ) : (2 : ZMod (2*h))*(h : ZMod (2*h)) = 0 := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*h)

private theorem mul_h_bit {h t : ℕ} :
    (t : ZMod (2*h))*(h : ZMod (2*h)) =
      if t%2=0 then 0 else (h : ZMod (2*h)) := by
  have ht : t=2*(t/2)+t%2 := by omega
  have he := congrArg (fun n : ℕ => (n : ZMod (2*h))) ht
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at he
  conv_lhs => rw [he]
  rw [add_mul, mul_comm (2 : ZMod (2*h)), mul_assoc, double_h, mul_zero, zero_add]
  by_cases ht₀ : t%2=0
  · simp [ht₀]
  · have ht₁ : t%2=1 := by omega
    simp [ht₀, ht₁]

theorem scale_equal_projected {h a R C : Nat} (hodd : h%2=1)
    (ha : a.Coprime h) (hR : R=a ∨ R=a+h) (hC : C=a ∨ C=a+h)
    (hs : ∀ x y : ℕ,
      (x=(h+1)/2 ∨ x=(h+1)/2+h) →
      (y=(h+1)/2 ∨ y=(h+1)/2+h) →
      Matching (·+·) (0 : ZMod (2*h)) (x : ZMod (2*h)) 0 (y : ZMod (2*h))) :
    Matching (·+·) (0 : ZMod (2*h)) (R : ZMod (2*h)) 0 (C : ZMod (2*h)) := by
  let s := (h+1)/2
  let t := 2*a+h
  have ht : t%2=1 := by dsimp [t]; omega
  have ht₂ : t.Coprime 2 := Nat.coprime_two_right.mpr ⟨t/2, by omega⟩
  have h₂ : (2 : ℕ).Coprime h :=
    (Nat.coprime_two_right.mpr ⟨h/2, by omega⟩ : h.Coprime 2).symm
  have htH : t.Coprime h :=
    Nat.coprime_add_self_left.mpr (Nat.coprime_mul_iff_left.mpr ⟨h₂, ha⟩)
  let u := ZMod.unitOfCoprime t (Nat.coprime_mul_iff_right.mpr ⟨ht₂, htH⟩)
  let E := stretch u
  have hE (x : ZMod (2*h)) : E x = x*(t : ZMod (2*h)) := rfl
  have hEh : E (h : ZMod (2*h)) = h := by
    rw [hE, mul_comm (h:ZMod (2*h)) (t:ZMod (2*h))]
    exact (mul_h_bit (h:=h) (t:=t)).trans (by simp [ht])
  have hEs : E (s : ZMod (2*h)) =
      (a : ZMod (2*h)) + ((a+s : ℕ) : ZMod (2*h))*(h : ZMod (2*h)) := by
    have hs₂ : 2*s=h+1 := by dsimp [s]; omega
    have he := congrArg (fun n : Nat => (n : ZMod (2*h))) hs₂
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at he
    rw [hE]
    dsimp only [t]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linear_combination (a : ZMod (2*h))*he
  have hAdd (x y : ZMod (2*h)) : E (x+y) = E x+E y := by
    simp only [hE, add_mul]
  have hzero : E 0 = 0 := by rw [hE, zero_mul]
  have hhNeg : (h : ZMod (2*h)) + h = 0 := by
    rw [← two_mul, double_h]
  have lift (r : Nat) (hr : r=a ∨ r=a+h) :
      ∃ x : Nat, (x=s ∨ x=s+h) ∧ E (x : ZMod (2*h)) = (r : ZMod (2*h)) := by
    rw [mul_h_bit (h:=h) (t:=a+s)] at hEs
    by_cases hb : (a+s)%2=0
    · simp only [if_pos hb, add_zero] at hEs
      rcases hr with rfl | rfl
      · exact ⟨s, Or.inl rfl, hEs⟩
      · exact ⟨s+h, Or.inr rfl, by simp only [Nat.cast_add,hAdd,hEs,hEh]⟩
    · simp only [if_neg hb] at hEs
      rcases hr with rfl | rfl
      · exact ⟨s+h, Or.inr rfl, by
          simp only [Nat.cast_add,hAdd,hEs,hEh,add_assoc,hhNeg,add_zero]⟩
      · exact ⟨s, Or.inl rfl, by simpa only [Nat.cast_add] using hEs⟩
  obtain ⟨x,hx,hx'⟩ := lift R hR
  obtain ⟨y,hy,hy'⟩ := lift C hC
  simpa only [hzero,hx',hy'] using transport E E E E.injective hAdd (hs x y hx hy)

#print axioms scale_equal_projected

end DensePrime.OddSameScale
