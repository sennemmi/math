import EightSeedScoreBound

namespace SunDistinctPowers.EightLocal
open scoped BigOperators

/-- A simple upper bound replacing sorting: every exterior point
contributes at most M, except members of a known small set which
may contribute one extra. -/
theorem exterior_sum_le_of_few_max {V : Type*} [DecidableEq V]
    (f : V → ℕ) (b heavy : Finset V) {M : ℕ}
    (h : ∀ i ∈ b, f i ≤ M + if i ∈ heavy then 1 else 0) :
    (∑ i ∈ b, f i) ≤ b.card*M + min b.card heavy.card := by
  calc
    _ ≤ ∑ i ∈ b, (M + if i ∈ heavy then 1 else 0) :=
      Finset.sum_le_sum (fun i hi => h i hi)
    _ = b.card*M + (b.filter fun i => i ∈ heavy).card := by
      rw [Finset.sum_add_distrib,← Finset.sum_filter]
      simp
    _ ≤ _ := by
      gcongr
      exact le_min (Finset.card_filter_le _ _) (Finset.card_le_card (fun i hi => (Finset.mem_filter.mp hi).2))

/-- Score pruning from a short seed, with a count of rare maxima.
This avoids enumerating any complete extension or sorting exterior scores. -/
theorem score_bound_of_seed_few_max {V : Type*} [DecidableEq V] (s : V → V → ℕ)
    (hs : ∀ i j, s i j = s j i) (hdiag : ∀ i, s i i=0)
    {whole core heavy : Finset V} (hcore : core ⊆ whole)
    {C M : ℕ}
    (hC : ∀ i ∈ whole, ∀ j ∈ whole, i≠j → s i j ≤ C)
    (hM : ∀ j ∈ whole, j ∉ core → (∑ i ∈ core, s i j) ≤
      M + if j ∈ heavy then 1 else 0) :
    directedScore s whole ≤ directedScore s core +
      (whole.card-core.card)*((whole.card-core.card)-1)*C +
      2*((whole.card-core.card)*M + min (whole.card-core.card) heavy.card) := by
  let b := whole \ core
  have hb : b.card = whole.card-core.card := Finset.card_sdiff_of_subset hcore
  have he : core ∪ b = whole := Finset.union_sdiff_of_subset hcore
  have hd : Disjoint core b := Finset.disjoint_sdiff
  have h₁ := directedScore_le s hdiag (b:=b)
    (fun i hi j hj hij => hC i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1 hij)
  have h₂ := exterior_sum_le_of_few_max (fun j => ∑ i ∈ core, s i j) b heavy
    (fun j hj => hM j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2)
  have hh := directedScore_union s hs hd
  rw [he] at hh
  rw [hb] at h₁ h₂
  omega

#print axioms score_bound_of_seed_few_max
end SunDistinctPowers.EightLocal
