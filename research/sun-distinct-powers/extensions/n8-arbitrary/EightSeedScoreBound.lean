import Mathlib

namespace SunDistinctPowers.EightLocal
open scoped BigOperators

/-- Doubled score is used to avoid division and parity in certificates. -/
def directedScore {V : Type*} (s : V → V → ℕ) (a : Finset V) : ℕ :=
  ∑ i ∈ a, ∑ j ∈ a, s i j

/-- Disjoint seed/exterior decomposition. Edges between the two parts
are counted in both directions. -/
theorem directedScore_union {V : Type*} [DecidableEq V] (s : V → V → ℕ)
    (hs : ∀ i j, s i j = s j i) {a b : Finset V} (hab : Disjoint a b) :
    directedScore s (a ∪ b) = directedScore s a + directedScore s b +
      2 * (∑ j ∈ b, ∑ i ∈ a, s i j) := by
  unfold directedScore
  rw [Finset.sum_union hab]
  simp_rw [Finset.sum_union hab,Finset.sum_add_distrib]
  have hswap : (∑ i ∈ a, ∑ j ∈ b, s i j) = ∑ j ∈ b, ∑ i ∈ a, s i j :=
    Finset.sum_comm
  have hsym : (∑ i ∈ b, ∑ j ∈ a, s i j) = ∑ i ∈ b, ∑ j ∈ a, s j i :=
    Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => hs _ _))
  rw [hswap,hsym]
  omega

/-- All exterior points have zero self-score; a uniform per-edge upper
bound pays only for the |b|(|b|-1) oriented pairs. -/
theorem directedScore_le {V : Type*} [DecidableEq V] (s : V → V → ℕ)
    (hdiag : ∀ i, s i i = 0) {b : Finset V} {C : ℕ}
    (h : ∀ i ∈ b, ∀ j ∈ b, i ≠ j → s i j ≤ C) :
    directedScore s b ≤ b.card*(b.card-1)*C := by
  unfold directedScore
  calc
    _ ≤ ∑ _ ∈ b, (b.card-1)*C := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Finset.sum_erase_add _ _ hi, hdiag,add_zero]
      calc
        _ ≤ ∑ _j ∈ b.erase i, C := by
          apply Finset.sum_le_sum
          intro j hj
          exact h i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
        _ = _ := by simp [Finset.card_erase_of_mem hi]
    _ = _ := by simp [Nat.mul_assoc]

/-- A seed can be discarded without enumerating any full extension. -/
theorem score_bound_of_seed {V : Type*} [DecidableEq V] (s : V → V → ℕ)
    (hs : ∀ i j, s i j = s j i) (hdiag : ∀ i, s i i=0)
    {whole core : Finset V} (hcore : core ⊆ whole)
    {C M : ℕ}
    (hC : ∀ i ∈ whole, ∀ j ∈ whole, i≠j → s i j ≤ C)
    (hM : ∀ j ∈ whole, j ∉ core → (∑ i ∈ core, s i j) ≤ M) :
    directedScore s whole ≤ directedScore s core +
      (whole.card-core.card)*((whole.card-core.card)-1)*C +
      2*((whole.card-core.card)*M) := by
  let b := whole \ core
  have hb : b.card = whole.card-core.card := Finset.card_sdiff_of_subset hcore
  have he : core ∪ b = whole := Finset.union_sdiff_of_subset hcore
  have hd : Disjoint core b := Finset.disjoint_sdiff
  have h₁ := directedScore_le s hdiag (b:=b)
    (fun i hi j hj hij => hC i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1 hij)
  have h₂ : (∑ j ∈ b, ∑ i ∈ core, s i j) ≤ b.card * M := by
    calc
      _ ≤ ∑ _ ∈ b, M := Finset.sum_le_sum (fun j hj =>
        hM j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)
      _ = _ := by simp
  have hh := directedScore_union s hs hd
  rw [he] at hh
  rw [hb] at h₁ h₂
  omega

#print axioms directedScore_union
#print axioms score_bound_of_seed
end SunDistinctPowers.EightLocal
