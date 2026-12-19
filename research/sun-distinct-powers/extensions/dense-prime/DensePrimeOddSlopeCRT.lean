import DensePrimeOddWeightedUnit
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin

/-! Odd composite modulus: only the two local choices 1 and 2 are
needed for a weighted progression. The residue 3 needs the stated
choice of sign for the second endpoint. -/
namespace DensePrime.OddSlopeCRT

open DensePrime.BinaryCarry

private def localSlope (a d p : Nat) : Nat :=
  if p=3 ∨ ¬ Nat.ModEq p d a then 1 else 2

private theorem local_good {h a d p : Nat} (hh : h%2=1) (hp : p.Prime) (hph : p∣h)
    (primitive : ∀ p : Nat, p.Prime → p∣h → p∣a → p∣d → False)
    (atThree : 3∣h → ¬ Nat.ModEq 3 d a) :
    ¬ p∣localSlope a d p ∧ ¬ p∣(localSlope a d p+1) ∧
      ¬ Nat.ModEq p d (localSlope a d p*a) := by
  have hpt := hp.two_le
  have hp₂ : p≠2 := by
    rintro rfl
    obtain ⟨k,hk⟩ := hph
    omega
  by_cases h₃ : p=3
  · subst p
    have hn := atThree hph
    simp only [localSlope,true_or,if_true,one_mul]
    exact ⟨by decide,by decide,hn⟩
  · by_cases he : Nat.ModEq p d a
    · have hgt : 3<p := by omega
      simp only [localSlope,h₃,he,not_true_eq_false,or_self,if_false]
      refine ⟨fun hd => ?_,fun hd => ?_,?_⟩
      · have := Nat.le_of_dvd (by decide : 0<2) hd
        omega
      · have := Nat.le_of_dvd (by decide : 0<2+1) hd
        omega
      · intro he₂
        have h_a : Nat.ModEq p a (a+a) := by simpa only [two_mul] using he.symm.trans he₂
        have h_z : Nat.ModEq p (a+0) (a+a) := by simpa only [Nat.add_zero] using h_a
        have h₀ := (Nat.ModEq.add_left_cancel' a h_z).symm
        exact primitive p hp hph (Nat.modEq_zero_iff_dvd.mp h₀)
          (Nat.modEq_zero_iff_dvd.mp (he.trans h₀))
    · simp only [localSlope,he,not_false_eq_true,or_true,if_true,one_mul]
      refine ⟨fun hd => ?_,fun hd => ?_,True.intro⟩
      · have := Nat.le_of_dvd (by decide : 0<1) hd
        omega
      · have := Nat.le_of_dvd (by decide : 0<1+1) hd
        omega

/-- Take only one residue modulo each distinct prime dividing the base;
prime powers are unnecessary to certify these three units. -/
theorem exists_natural_slope {h a d : Nat} (hh : h%2=1)
    (primitive : ∀ p : Nat, p.Prime → p∣h → p∣a → p∣d → False)
    (atThree : 3∣h → ¬ Nat.ModEq 3 d a) :
    ∃ s : Nat, s.Coprime h ∧ (s+1).Coprime h ∧
      ∀ p : Nat, p.Prime → p∣h → ¬ Nat.ModEq p d (s*a) := by
  let t := h.primeFactors
  have ht : ∀ p ∈ t, id p≠0 := fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hpair : (↑t : Set Nat).Pairwise (Function.onFun Nat.Coprime id) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne
  let S := Nat.chineseRemainderOfFinset (localSlope a d) id t ht hpair
  have hnot {p : Nat} (hp : p.Prime) (hd : p∣h) :
      ¬ p∣S.val ∧ ¬ p∣(S.val+1) ∧ ¬ Nat.ModEq p d (S.val*a) := by
    have hm : p ∈ t := (Nat.mem_primeFactors_iff_mem_primeFactorsList).2
      ((Nat.mem_primeFactorsList (by omega : h≠0)).2 ⟨hp,hd⟩)
    have he : Nat.ModEq p S.val (localSlope a d p) := S.property p hm
    obtain ⟨ha,hb,hc⟩ := local_good hh hp hd primitive atThree
    refine ⟨fun H => ha (Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr H))),
      fun H => hb (Nat.modEq_zero_iff_dvd.mp ((he.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr H))),?_⟩
    exact fun H => hc (H.trans (he.mul (Nat.ModEq.refl a)))
  exact ⟨S.val,(Nat.coprime_of_dvd (fun p hp h => (hnot hp h).1)).symm,
    (Nat.coprime_of_dvd (fun p hp h => (hnot hp h).2.1)).symm,fun p hp hd => (hnot hp hd).2.2⟩

/-- Exact ring form of the same slope choice, with the step also supplied
as an actual unit in the possibly composite residue ring. -/
theorem exists_weighted_units {h a d : Nat} (hh : h%2=1)
    (primitive : ∀ p : Nat, p.Prime → p∣h → p∣a → p∣d → False)
    (atThree : 3∣h → ¬ Nat.ModEq 3 d a) :
    ∃ slope μ u : (ZMod h)ˣ,
      (μ:ZMod h)=1+(slope:ZMod h) ∧ (u:ZMod h)=(↑slope⁻¹:ZMod h)*(d:ZMod h)-(a:ZMod h) := by
  obtain ⟨s,hs,hss,havoid⟩ := exists_natural_slope hh primitive atThree
  let D := d+s*a*h-s*a
  have hd : s*a≤d+s*a*h := by
    have hh' : 1≤h := by omega
    have hm := Nat.mul_le_mul_left (s*a) hh'
    simp only [Nat.mul_one] at hm
    omega
  have hD : D+s*a=d+s*a*h := Nat.sub_add_cancel hd
  have hcD : D.Coprime h := by
    apply Nat.Coprime.symm
    apply Nat.coprime_of_dvd
    intro p hp hph hpD
    have h₀ : Nat.ModEq p (s*a*h) 0 :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hph (s*a))
    have h₁ : Nat.ModEq p (D+s*a) (s*a) := by
      simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr hpD).add_right (s*a)
    have h₂ : Nat.ModEq p (D+s*a) d := by
      rw [hD]
      simpa only [Nat.add_zero] using (Nat.ModEq.refl d).add h₀
    exact havoid p hp hph (h₂.symm.trans h₁)
  let slope : (ZMod h)ˣ := ZMod.unitOfCoprime s hs
  let μ : (ZMod h)ˣ := ZMod.unitOfCoprime (s+1) hss
  let u : (ZMod h)ˣ := slope⁻¹ * ZMod.unitOfCoprime D hcD
  have hhD := congrArg (fun n : Nat => (n:ZMod h)) hD
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] at hhD
  have hev : (D:ZMod h)=(d:ZMod h)-(slope:ZMod h)*(a:ZMod h) := by
    change (D:ZMod h)=(d:ZMod h)-((ZMod.unitOfCoprime s hs : (ZMod h)ˣ):ZMod h)*(a:ZMod h)
    rw [ZMod.coe_unitOfCoprime]
    linear_combination hhD
  refine ⟨slope,μ,u,?_,?_⟩
  · simp [slope,μ,add_comm]
  · have he : (↑slope⁻¹:ZMod h)*(slope:ZMod h)=1 := by simp
    change (↑slope⁻¹:ZMod h)*(↑(ZMod.unitOfCoprime D hcD):(ZMod h))=_
    rw [ZMod.coe_unitOfCoprime,hev,mul_sub,←mul_assoc,he,one_mul]

/-- Composes the elementary CRT slope with the actual weighted lift. -/
theorem primitive_nondegenerate_two_hole {h A D : Nat} (hh : h%2=1)
    (primitive : ∀ p : Nat, p.Prime → p∣h → p∣A → p∣D → False)
    (atThree : 3∣h → ¬ Nat.ModEq 3 D A)
    (ha : (A:ZMod h)≠0) (hd : (D:ZMod h)≠0) (had : (A:ZMod h)+(D:ZMod h)≠0)
    (r₀ ra c₀ cb : Bool) :
    DensePrime.PathSlots.Rainbow h (encode h 0 r₀) (encode h (A:ZMod h).val ra)
      (encode h 0 c₀) (encode h (D:ZMod h).val cb) := by
  letI : NeZero h := ⟨by omega⟩
  obtain ⟨slope,μ,u,hμ,hu⟩ := exists_weighted_units hh primitive atThree
  exact OddWeightedUnit.weighted_unit_two_hole (A:ZMod h) (D:ZMod h)
    slope μ u hμ hu ha hd had r₀ ra c₀ cb

#print axioms exists_natural_slope
#print axioms exists_weighted_units
#print axioms primitive_nondegenerate_two_hole

end DensePrime.OddSlopeCRT
