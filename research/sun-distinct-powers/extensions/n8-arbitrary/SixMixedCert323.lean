import SixMixedSeedTransfer

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [162, 108, 81, 194, 54, 2, 216, 162, 65, 108, 3, 163, 243, 259, 162, 4, 2, 109, 130, 216, 5, 164, 217, 82, 270, 6, 3, 2, 163, 195]

private def seeds : List (List ℕ) := [[1, 3, 9, 54], [1, 3, 18, 54], [1, 3, 18, 108], [1, 6, 9, 54], [1, 6, 18, 54], [1, 6, 18, 108], [1, 6, 36, 54], [1, 6, 36, 108], [1, 6, 36, 216], [1, 9, 54, 163]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bag_eq : ratioBag 6 323 = bag := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem seen : (allSimpleSeeds 6 323 4).all (fun s => decide (s ∈ seeds)) = true := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound0 : seedBudgetBag 6 323 bag [1, 3, 9, 54] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound1 : seedBudgetBag 6 323 bag [1, 3, 18, 54] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound2 : seedBudgetBag 6 323 bag [1, 3, 18, 108] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound3 : seedBudgetBag 6 323 bag [1, 6, 9, 54] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound4 : seedBudgetBag 6 323 bag [1, 6, 18, 54] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound5 : seedBudgetBag 6 323 bag [1, 6, 18, 108] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound6 : seedBudgetBag 6 323 bag [1, 6, 36, 54] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound7 : seedBudgetBag 6 323 bag [1, 6, 36, 108] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound8 : seedBudgetBag 6 323 bag [1, 6, 36, 216] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound9 : seedBudgetBag 6 323 bag [1, 9, 54, 163] < 60 := by decide


theorem six_unit_matching_323 (x : Fin 6 → (ZMod 323)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 323 := by
    have hp := Nat.minFac_prime (by decide : 323 ≠ 1)
    have hb := Nat.minFac_dvd 323
    by_contra! hc
    generalize he : Nat.minFac 323 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  intro s hs
  have hh := of_decide_eq_true (List.all_eq_true.mp seen s hs)
  rw [bag_eq]
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9


#print axioms six_unit_matching_323

end SunDistinctPowers.EightLocal.SeedChecker
