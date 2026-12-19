import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped BigOperators
namespace DensePrime.PartitionIE

variable {I A : Type*} [Fintype I] [DecidableEq I]

def Preserves (x : I → A) (p : Equiv.Perm I) : Prop := ∀ i, x (p i) = x i

noncomputable def signedTerm (x : I → A) (p : Equiv.Perm I) : ℤ := by
  classical
  exact if Preserves x p then (Equiv.Perm.sign p : ℤ) else 0

noncomputable def distinctIndicator (x : I → A) : ℤ := by
  classical
  exact if Function.Injective x then 1 else 0

private theorem swap_preserves {x : I → A} {a b : I} (h : x a = x b) :
    Preserves x (Equiv.swap a b) := by
  intro i
  by_cases ha : i = a
  · subst i
    simpa using h.symm
  · by_cases hb : i = b
    · subst i
      simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- Sign cancellation inside the stabilizer of the equality partition.
This is the involution step of partition inclusion–exclusion. -/
theorem sum_signedTerm (x : I → A) :
    (∑ p : Equiv.Perm I, signedTerm x p) = distinctIndicator x := by
  classical
  by_cases hinj : Function.Injective x
  · rw [distinctIndicator, if_pos hinj, Finset.sum_eq_single 1]
    · simp [signedTerm, Preserves]
    · intro p _ hp
      have hnp : ¬ Preserves x p := by
        intro he
        apply hp
        ext i
        exact hinj (he i)
      simp [signedTerm, hnp]
    · simp
  · have hpair : ∃ i j, i ≠ j ∧ x i = x j := by
      apply Classical.byContradiction
      intro hno
      apply hinj
      intro i j h
      by_cases he : i = j
      · exact he
      · exact (hno ⟨i,j,he,h⟩).elim
    obtain ⟨a,b,hab,hx⟩ := hpair
    let τ := Equiv.swap a b
    have hp : Preserves x τ := swap_preserves hx
    have hp' (p : Equiv.Perm I) : Preserves x (τ * p) ↔ Preserves x p := by
      have hh (i : I) : x (τ i) = x i := hp i
      unfold Preserves
      simp only [Equiv.Perm.mul_apply, hh]
    have hsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
    have hterm (p : Equiv.Perm I) : signedTerm x (τ * p) = -signedTerm x p := by
      by_cases h : Preserves x p
      · simp [signedTerm, hp', h, Equiv.Perm.sign_mul, hsign]
      · simp [signedTerm, hp', h]
    have hsum := Equiv.sum_comp (Equiv.mulLeft τ) (signedTerm x)
    change (∑ p : Equiv.Perm I, signedTerm x (τ * p)) =
      ∑ p : Equiv.Perm I, signedTerm x p at hsum
    simp only [hterm, Finset.sum_neg_distrib] at hsum
    rw [distinctIndicator, if_neg hinj]
    omega

/-- The weighted signed-permutation form of inclusion–exclusion, prior to
grouping permutations by their cycle partition. -/
theorem weighted_partition_ie [Fintype A] {R : Type*} [Ring R] (w : (I → A) → R) :
    (∑ x : I → A, (distinctIndicator x : R) * w x) =
      ∑ p : Equiv.Perm I, ∑ x : I → A, (signedTerm x p : R) * w x := by
  classical
  calc
    (∑ x : I → A, (distinctIndicator x : R) * w x) =
        ∑ x : I → A, (∑ p : Equiv.Perm I, (signedTerm x p : R)) * w x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Int.cast_sum, sum_signedTerm]
    _ = ∑ p : Equiv.Perm I, ∑ x : I → A, (signedTerm x p : R) * w x := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm

#print axioms sum_signedTerm
#print axioms weighted_partition_ie

end DensePrime.PartitionIE
