import DensePrimeSignedLift
import RealMatchingComplete
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Signed lifting after normalization: a closed cycle lifts to an
integer product identity because the modulus exceeds the size of the
difference. A separate theorem applies the frozen signed real matching
to any verified collision-reflecting assignment of column potentials.
The construction of those potentials from all cycle identities is an
independent step, not assumed to have been verified by this file. -/
open scoped BigOperators
namespace DensePrime.SignedCycle

private theorem mul_unit_cancel {R : Type*} [CommRing R] (u : Rˣ) (a b : R)
    (h : a*(u:R)=b*(u:R)) : a=b := by
  have hu : (u:R)*(↑u⁻¹:R)=1 := by simp
  have hh := congrArg (fun z : R => z * (↑u⁻¹:R)) h
  simpa only [mul_assoc,hu,mul_one] using hh

private theorem abs_prod_bounded {m : ℕ} (M : ℤ) (hM : 0 ≤ M)
    (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ M) : |∏ i, a i| ≤ M^m := by
  classical
  have h (S : Finset (Fin m)) : |∏ i ∈ S, a i| ≤ M^S.card := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi,abs_mul,Finset.card_insert_of_notMem hi,pow_succ']
      exact mul_le_mul (ha i) ih (abs_nonneg _) hM
  simpa only [Finset.card_univ,Fintype.card_fin] using h Finset.univ

/-- All simultaneous collision equations along a cycle multiply to an
integer identity when the modulus is bigger than both signed products.
The index permutation may in fact have several cycles. -/
theorem integral_cycle_balance {d m : ℕ} (M : ℤ) (hM : 0 ≤ M)
    (a b : Fin m → ℤ) (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ M)
    (x : Fin m → (ZMod d)ˣ) (next : Equiv.Perm (Fin m))
    (he : ∀ i, (a i : ZMod d)*(x i : ZMod d)=
      (b i : ZMod d)*(x (next i) : ZMod d))
    (hd : 2*M^m < (d:ℤ)) :
    (∏ i, a i) = ∏ i, b i := by
  have hprod : (∏ i, (a i : ZMod d)*(x i : ZMod d)) =
      ∏ i, (b i : ZMod d)*(x (next i) : ZMod d) :=
    Finset.prod_congr rfl (fun i _ => he i)
  have hperm : (∏ i, (x (next i):ZMod d)) = ∏ i, (x i:ZMod d) :=
    Equiv.prod_comp next (fun i => (x i:ZMod d))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,hperm] at hprod
  let U : (ZMod d)ˣ := ∏ i, x i
  have hu : (U:ZMod d) = ∏ i, (x i:ZMod d) := by simp [U]
  have hmod : ((∏ i, a i : ℤ) : ZMod d) = ((∏ i, b i : ℤ) : ZMod d) := by
    rw [← hu] at hprod
    simpa only [Int.cast_prod] using mul_unit_cancel U _ _ hprod
  let A : ℤ := ∏ i, a i
  let B : ℤ := ∏ i, b i
  have hab : ((A-B : ℤ) : ZMod d)=0 := by simp only [Int.cast_sub,hmod,sub_self,A,B]
  obtain ⟨j,hj⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hab
  have hA : |A| ≤ M^m := abs_prod_bounded M hM a ha
  have hB : |B| ≤ M^m := abs_prod_bounded M hM b hb
  have habs : |A-B| ≤ 2*M^m := by
    have ht : |A-B| ≤ |A|+|B| := abs_sub _ _
    linarith only [ht,hA,hB]
  by_contra hh
  have hjne : j ≠ 0 := by
    intro hzero
    apply hh
    change A=B
    rw [hzero,mul_zero] at hj
    exact sub_eq_zero.mp hj
  have hj1 : 1 ≤ |j| := by
    by_cases hjp : 0 ≤ j
    · rw [abs_of_nonneg hjp]
      omega
    · rw [abs_of_neg (lt_of_not_ge hjp)]
      omega
  have hD : (d:ℤ) ≤ |A-B| := by
    rw [hj,abs_mul,abs_of_nonneg (Int.natCast_nonneg d)]
    exact le_mul_of_one_le_right (Int.natCast_nonneg d) hj1
  linarith only [hD,habs,hd]

/-- An injective nonzero signed real model that reflects every collision
immediately gives a genuine rainbow permutation for the original board. -/
theorem matching_of_signed_potentials {k : ℕ} {Z : Type*}
    (hk : 3 ≤ k) (w x : Fin k → ℝ)
    (hw : Function.Injective w) (hx : Function.Injective x)
    (hw₀ : ∀ i, w i ≠ 0) (hx₀ : ∀ i, x i ≠ 0)
    (board : Fin k → Fin k → Z)
    (hreflect : ∀ i j a b, board i a = board j b → w i*x a=w j*x b) :
    ∃ s : Equiv.Perm (Fin k), Function.Injective (fun i => board i (s i)) := by
  obtain ⟨s,hs⟩ := SunDistinctPowers.RealMatchingComplete.signed_real_matching hk w x hw hx hw₀ hx₀
  refine ⟨s,?_⟩
  intro i j he
  exact hs (hreflect i j (s i) (s j) he)

#print axioms integral_cycle_balance
#print axioms matching_of_signed_potentials

end DensePrime.SignedCycle
