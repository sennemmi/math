import EightSeedNormalizeSound
import EightSeedFrequency

namespace SunDistinctPowers.EightLocal.SeedChecker

/-- Scoring as an ordered list of row fibres, without identifying
equal row ratios or relying on an injective column projection. -/
def rowFibreListScore (m d a b : ℕ) : ℕ :=
  ((List.range m).map fun i =>
    ((List.range m).filter fun j =>
      j ≠ i ∧ ((i+1)*a)%d = ((j+1)*b)%d).length).sum

theorem ratioBag_count_eq {m d a b : ℕ} (hd : 1 < d) (hm : m < d.minFac) (hb : b < d) :
    ((ratioBag m d).map fun r => (a*r)%d).count b = rowFibreListScore m d a b := by
  simp only [ratioBag,rowFibreListScore,List.count_eq_countP,List.countP_map,List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  change (((List.range m).filter (fun j => decide (j ≠ i))).map
    (fun j => ((i+1)*((List.range m).map (fun w => inverse d (w+1)))[j]!)%d)).countP
    (fun r => (a*r)%d == b) = _
  rw [List.countP_map,List.countP_eq_length_filter]
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' := List.mem_range.mp hj
  have ht : ((List.range m).map (fun w => inverse d (w+1)))[j]! = inverse d (j+1) := by
    rw [getElem!_pos _ _ (by simpa using hj')] <;> simp
  simp only [Function.comp_apply,ht]
  have hc : Nat.Coprime (j+1) d :=
    (Nat.coprime_of_lt_minFac (by omega) (by omega : j+1 < d.minFac)).symm
  rw [Bool.eq_iff_iff]
  change ((_ && _) = true ↔ _ = true)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,residueImage_iff hd hb hc]
  exact and_comm

/-- Collecting the individual ratio images into a bag sums all cross
scores, including their multiplicities. -/
theorem seedBag_count_eq {m d b : ℕ} (hd : 1 < d) (hm : m < d.minFac) (hb : b < d)
    (s : List ℕ) :
    (s.flatMap fun a => (ratioBag m d).map fun r => (a*r)%d).count b =
        (s.map fun a => rowFibreListScore m d a b).sum := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    simp only [List.flatMap_cons,List.count_append,List.map_cons,List.sum_cons]
    rw [ratioBag_count_eq hd hm hb,ih]

#print axioms ratioBag_count_eq
#print axioms seedBag_count_eq
end SunDistinctPowers.EightLocal.SeedChecker