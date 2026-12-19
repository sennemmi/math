import SixMixedSeedTransfer

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [540, 360, 270, 216, 180, 2, 720, 540, 432, 360, 3, 541, 810, 648, 540, 4, 2, 361, 864, 720, 5, 542, 721, 271, 900, 6, 3, 2, 541, 217]

private def seeds : List (List ℕ) := [[1, 5, 30, 180], [1, 6, 30, 180], [1, 6, 36, 180], [1, 6, 36, 216]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bag_eq : ratioBag 6 1079 = bag := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem seen : (allSimpleSeeds 6 1079 4).all (fun s => decide (s ∈ seeds)) = true := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound0 : seedBudgetBag 6 1079 bag [1, 5, 30, 180] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound1 : seedBudgetBag 6 1079 bag [1, 6, 30, 180] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound2 : seedBudgetBag 6 1079 bag [1, 6, 36, 180] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound3 : seedBudgetBag 6 1079 bag [1, 6, 36, 216] < 60 := by decide


theorem six_unit_matching_1079 (x : Fin 6 → (ZMod 1079)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 1079 := by
    have hp := Nat.minFac_prime (by decide : 1079 ≠ 1)
    have hb := Nat.minFac_dvd 1079
    by_contra! hc
    generalize he : Nat.minFac 1079 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  intro s hs
  have hh := of_decide_eq_true (List.all_eq_true.mp seen s hs)
  rw [bag_eq]
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3


#print axioms six_unit_matching_1079

end SunDistinctPowers.EightLocal.SeedChecker
