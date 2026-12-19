import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! The numerical certified lower bound for the pure common-pair main term
(11). This file does not count the diagrams producing the coefficients. -/

namespace DensePrime.CommonPairMain

open scoped BigOperators

def signTerm (a : Nat → ℝ) (j : Nat) := if j%2=0 then a j else -a j
def signed (a : Nat → ℝ) (n : Nat) := ∑ j ∈ Finset.range n, signTerm a j

private theorem signed_succ (a : Nat → ℝ) (n : Nat) :
    signed a (n+1) = signed a n+signTerm a n := by
  unfold signed
  rw [Finset.sum_range_succ]

theorem alternating_lower (a : Nat → ℝ) (ha₀ : a 0=1) (ha₁ : a 1=1/2)
    (ha : ∀ j, 0≤a j) (hm : ∀ j, a (j+1)≤a j) (N : Nat) (hN : 0<N) :
    (1/2:ℝ) ≤ signed a N := by
  have hpair (m : Nat) : (1/2:ℝ) ≤ signed a (2*m+2) := by
    induction m with
    | zero =>
      change (1/2:ℝ) ≤ signed a 2
      norm_num [signed,signTerm,Finset.sum_range_succ,ha₀,ha₁]
    | succ m ih =>
      have he : (2*m+2)%2=0 := by omega
      have ho : (2*m+2+1)%2≠0 := by omega
      rw [show 2*(m+1)+2=2*m+2+1+1 by omega,signed_succ,signed_succ]
      simp only [signTerm,he,ho,if_true,if_false]
      linarith only [ih,hm (2*m+2)]
  by_cases he : N=1
  · subst N
    norm_num [signed,signTerm,Finset.sum_range_succ,ha₀]
  · let m := N/2-1
    have hem : N=2*m+2 ∨ N=2*m+2+1 := by dsimp [m]; omega
    rcases hem with hm' | hm'
    · rw [hm']; exact hpair m
    · have hep : (2*m+2)%2=0 := by omega
      rw [hm',signed_succ]
      simp only [signTerm,hep,if_true]
      exact (hpair m).trans (le_add_of_nonneg_right (ha (2*m+2)))

noncomputable def coeff (n : Nat) : ℝ := (1/2)^n / (n.factorial : ℝ)

theorem coeff_nonneg (n : Nat) : 0≤coeff n := by
  unfold coeff
  positivity

private theorem coeff_ratio (n : Nat) :
    coeff (n+1) = coeff n/(2*((n:ℝ)+1)) := by
  have hf : (n.factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn : (n:ℝ)+1 ≠ 0 := by positivity
  unfold coeff
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,pow_succ]
  field_simp [hf,hn]

theorem coeff_step (n : Nat) : coeff (n+1)≤coeff n := by
  rw [coeff_ratio]
  have hn : (0:ℝ)≤n := by positivity
  exact div_le_self (coeff_nonneg n) (by linarith only [hn])

private theorem geom_sum_bound (n : Nat) : (∑ j ∈ Finset.range n, (1/2:ℝ)^j) ≤ 2 := by
  have he (m : Nat) : (∑ j ∈ Finset.range m, (1/2:ℝ)^j) + 2*(1/2:ℝ)^m=2 := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ,pow_succ]
      linarith only [ih]
  have hn : 0≤(1/2:ℝ)^n := by positivity
  linarith only [he n,hn]

theorem coeff_sum_bound (n : Nat) : (∑ j ∈ Finset.range n, coeff j)≤2 := by
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_)) (geom_sum_bound n)
  unfold coeff
  have hnat : 1 ≤ j.factorial := Nat.factorial_pos j
  have hf : 1 ≤ (j.factorial:ℝ) := by exact_mod_cast hnat
  exact div_le_self (by positivity) hf

/-- Once (11)'s weights differ from 1 by at most 1/1000, its truncated
alternating main term is bounded below uniformly. -/
theorem normalized_common_pair_main (W : Nat → ℝ) (N : Nat) (hN : N>0)
    (hW : ∀ j, j<N → |W j-1|≤1/1000) :
    (1/2:ℝ)-2/1000 ≤
      ∑ j ∈ Finset.range N, signTerm coeff j * W j := by
  have hlow : (1/2:ℝ) ≤ signed coeff N :=
    alternating_lower coeff (by norm_num [coeff]) (by norm_num [coeff])
      coeff_nonneg coeff_step N hN
  have hsum :
      (∑ j ∈ Finset.range N, (signTerm coeff j - coeff j/1000)) ≤
        ∑ j ∈ Finset.range N, signTerm coeff j * W j := by
    apply Finset.sum_le_sum
    intro j hj
    have hε := abs_le.mp (hW j (Finset.mem_range.mp hj))
    by_cases hpar : j%2=0
    · simp only [signTerm,if_pos hpar]
      have hh := mul_le_mul_of_nonneg_left hε.1 (coeff_nonneg j)
      linarith only [hh]
    · simp only [signTerm,if_neg hpar]
      have hh := mul_le_mul_of_nonneg_left hε.2 (coeff_nonneg j)
      linarith only [hh]
  have hh :
      (∑ j ∈ Finset.range N, (signTerm coeff j - coeff j/1000)) =
        signed coeff N-(∑ j ∈ Finset.range N, coeff j)/1000 := by
    simp only [Finset.sum_sub_distrib, signed, div_eq_mul_inv, Finset.sum_mul]
  rw [hh] at hsum
  linarith only [hsum,hlow,coeff_sum_bound N]

#print axioms alternating_lower
#print axioms coeff_sum_bound
#print axioms normalized_common_pair_main

end DensePrime.CommonPairMain
