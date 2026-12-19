import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

namespace DensePrime.MajorArcRank

open Module

private def next {n : Nat} (i : Fin (n+1)) : Fin (n+1) :=
  if h : i.val + 1 < n + 1 then ⟨i.val+1,h⟩ else 0

/-- The unsigned consecutive edge-sum operator on a cycle. -/
def cycleMap (K : Type*) [Field K] (n : Nat) :
    (Fin (n+1) → K) →ₗ[K] (Fin (n+1) → K) where
  toFun x i := x i + x (next i)
  map_add' := by
    intro x y
    funext i
    simp only [Pi.add_apply]
    abel
  map_smul' := by
    intro a x
    funext i
    simp [mul_add]

/-- A vector in the cycle kernel is determined by its value at vertex zero. -/
theorem cycleKernel_eval_injective (K : Type*) [Field K] (n : Nat) :
    Function.Injective (fun x : LinearMap.ker (cycleMap K n) => x.val 0) := by
  intro x y eq
  have hx := LinearMap.mem_ker.mp x.property
  have hy := LinearMap.mem_ker.mp y.property
  apply Subtype.ext
  funext i
  have all : ∀ m (hm : m < n+1), x.val ⟨m,hm⟩ = y.val ⟨m,hm⟩ := by
    intro m
    induction m with
    | zero => intro hm; exact eq
    | succ m ih =>
      intro hm
      let j : Fin (n+1) := ⟨m, by omega⟩
      have ht : next j = ⟨m+1,hm⟩ := by simp [next, j, hm]
      have a := congrFun hx j
      have b := congrFun hy j
      change x.val j + x.val (next j) = 0 at a
      change y.val j + y.val (next j) = 0 at b
      rw [ht] at a b
      have he : x.val j = y.val j := ih (by omega)
      apply add_left_cancel (a := x.val j)
      calc
        x.val j + x.val ⟨m+1, hm⟩ = 0 := a
        _ = y.val j + y.val ⟨m+1, hm⟩ := b.symm
        _ = x.val j + y.val ⟨m+1, hm⟩ := by rw [he]
  exact all i.val i.isLt

/-- Rank lower bound for unsigned cycle incidence (in particular every even cycle). -/
theorem cycle_rank_ge (K : Type*) [Field K] (n : Nat) :
    n ≤ Module.finrank K (LinearMap.range (cycleMap K n)) := by
  let ev : LinearMap.ker (cycleMap K n) →ₗ[K] K :=
    { toFun := fun x => x.val 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective ev := cycleKernel_eval_injective K n
  have hk : Module.finrank K (LinearMap.ker (cycleMap K n)) ≤ 1 := by
    simpa using (LinearMap.finrank_le_finrank_of_injective he)
  have hd : Module.finrank K (LinearMap.range (cycleMap K n)) +
      Module.finrank K (LinearMap.ker (cycleMap K n)) = n+1 := by
    simpa [Module.finrank_pi_fintype] using (cycleMap K n).finrank_range_add_finrank_ker
  omega

/-- Arithmetic part of the round-five large-deficit alternative. -/
theorem large_deficit {E x y h : ℝ}
    (h₁ : h ≤ x) (h₂ : h ≤ 2*y) (he : E ≤ (h-x-2*y)/4) :
    E ≤ -(x+y)/6 := by
  linarith

/-- Arithmetic part of the round-five paired-component alternative.
The parity-completion loss is represented by ε ≤ D/3. -/
theorem small_deficit {E D r ε : ℝ}
    (he : E ≤ -r/32 + (11/16)*D + ε/4) (hp : ε ≤ D/3) :
    E ≤ -r/32 + (37/48)*D := by
  linarith

theorem round5_exponent {E D r b δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12) (hb : b ≤ 2*D)
    (hA : E ≤ -D/6) (hB : E ≤ -r/32 + (37/48)*D) :
    E + δ*b ≤ -r/180 + δ*r/15 := by
  have hb' := mul_le_mul_of_nonneg_left hb hδ
  by_cases hD : D ≤ r/30
  · have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ 37/48 + 2*δ by linarith)
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left (le_of_not_ge hD)
      (show 0 ≤ 1/6 - 2*δ by linarith)
    nlinarith

/-- Sharper round-six exponent from the rank of uncompleted partial pairings. -/
theorem round6_exponent {E x y r b δ : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/12) (hb : b ≤ 2*(x+y))
    (h₁ : E ≤ -x/4) (h₂ : E ≤ -y/2)
    (h₃ : E ≤ -r/16 + x/2 + (5/8)*y) :
    E + δ*b ≤ -(1-12*δ)*r/68 := by
  have hs : r/68 ≤ -E := by linarith
  have hb' : b ≤ 12 * (-E) := by linarith
  have hq := mul_le_mul_of_nonneg_left hb' hδ
  have hr := mul_le_mul_of_nonneg_left hs (show 0 ≤ 1-12*δ by linarith)
  nlinarith

#print axioms cycle_rank_ge
#print axioms round5_exponent
#print axioms round6_exponent

end DensePrime.MajorArcRank
