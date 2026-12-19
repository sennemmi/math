import DensePrimeCliquePermutations
import Mathlib.Tactic.Linarith

/-! Local collision loads: each collision contributes exactly twice to
the total column load. The weight bound is stated independently of a
particular proof of the colour multiplicity counting identities. -/
namespace DensePrime.NormalBoardLoads

open DensePrime.CliqueBoard DensePrime.CliquePermutations
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

theorem sum_column_load (q : ι → ι → Γ) :
    (∑ j, (colLine q j).card) = 2 * Fintype.card (Collision q) := by
  classical
  have H (j : ι) : (colLine q j).card =
      ∑ a : Collision q, if j ∈ cols (event a) then 1 else 0 := by
    rw [colLine,Finset.card_eq_sum_ones,Finset.sum_filter]
  simp_rw [H]
  rw [Finset.sum_comm]
  have K (a : Collision q) : (∑ j : ι, if j ∈ cols (event a) then (1:Nat) else 0) = 2 := by
    rw [← Finset.sum_filter]
    have h : (Finset.univ.filter (fun j => j ∈ cols (event a))) = cols (event a) := by ext j; simp
    rw [h,← Finset.card_eq_sum_ones]
    simp [cols,(event a).cols_ne]
  simp_rw [K]
  simp [Nat.mul_comm]

/-- A line load is the sum of its collision weights. If its square-energy
is within the total column budget, the heterogeneous bound follows. -/
theorem row_energy_bound {J : Type*} [Fintype J] (w : J → ℝ) (C : ℝ)
    (hE : (∑ j, (w j)^2) ≤ (Fintype.card J : ℝ)*C) :
    (∑ j, w j)^2 ≤ (Fintype.card J : ℝ)^2*C := by
  classical
  let k : ℝ := Fintype.card J
  let S : ℝ := ∑ j, w j
  let Q : ℝ := ∑ j, (w j)^2
  have hCauchy : S^2 ≤ k*Q := by
    by_cases h : k=0
    · have hcard : Fintype.card J=0 := by
        dsimp [k] at h
        exact_mod_cast h
      have hnone : IsEmpty J := Fintype.card_eq_zero_iff.mp hcard
      simp [S,k,hcard]
    · have hk0 : 0≤k := by dsimp [k]; positivity
      have hk : 0<k := lt_of_le_of_ne hk0 (Ne.symm h)
      have hpos : 0 ≤ ∑ j, (k*w j-S)^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hcalc : (∑ j, (k*w j-S)^2) = k*(k*Q-S^2) := by
        calc
          _ = ∑ j, (k^2*(w j)^2 - (2*k*S)*w j + S^2) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = k^2*Q - (2*k*S)*S + k*S^2 := by
            simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
              ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] <;> rfl
          _ = _ := by ring
      rw [hcalc] at hpos
      by_contra hn
      have hh := mul_neg_of_pos_of_neg hk (sub_neg.mpr (lt_of_not_ge hn))
      exact (not_lt_of_ge hpos) hh
  have hk0 : 0≤k := by dsimp [k]; positivity
  have hQ : Q≤k*C := hE
  calc
    _ = S^2 := rfl
    _ ≤ k*Q := hCauchy
    _ ≤ k*(k*C) := mul_le_mul_of_nonneg_left hQ hk0
    _ = _ := by dsimp [k]; ring

/-- Abstract exact-count interface, with multiplicities and distinct row
colours supplied by the incidence computation. -/
theorem row_load_of_exact_counts (q : ι → ι → Γ) (r : ι)
    (a : Γ → ℝ) (T : Finset Γ) (C : ℝ)
    (hT : ∀ j, q r j ∈ T)
    (hinj : Function.Injective (q r))
    (ha : ∀ z ∈ T, 1 ≤ a z)
    (hrow : ((rowLine q r).card : ℝ) = ∑ j, (a (q r j)-1))
    (henergy : (∑ z ∈ T, a z*(a z-1)) = ∑ j, ((colLine q j).card : ℝ))
    (hcol : ∀ j, ((colLine q j).card : ℝ) ≤ C) :
    ((rowLine q r).card : ℝ)^2 ≤ (Fintype.card ι : ℝ)^2*C := by
  classical
  rw [hrow]
  apply row_energy_bound
  let Q : Γ → ℝ := fun z => a z*(a z-1)
  let U : Finset Γ := Finset.univ.image (q r)
  have hsub : U ⊆ T := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact hT j
  calc
    (∑ j, (a (q r j)-1)^2) ≤ ∑ j, Q (q r j) := by
      apply Finset.sum_le_sum
      intro j _
      have h := ha (q r j) (hT j)
      dsimp [Q]
      nlinarith
    _ = ∑ z ∈ U, Q z := by
      exact (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ ∑ z ∈ T, Q z := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro z hz _
      exact mul_nonneg (by linarith [ha z hz]) (by linarith [ha z hz])
    _ = ∑ j, ((colLine q j).card : ℝ) := henergy
    _ ≤ ∑ _j : ι, C := Finset.sum_le_sum (fun j _ => hcol j)
    _ = _ := by simp [nsmul_eq_mul]

#print axioms sum_column_load
#print axioms row_energy_bound
#print axioms row_load_of_exact_counts

end DensePrime.NormalBoardLoads
