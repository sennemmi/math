import SixMixedSeedTransfer

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [450, 300, 225, 180, 150, 2, 600, 450, 360, 300, 3, 451, 675, 540, 450, 4, 2, 301, 720, 600, 5, 452, 601, 226, 750, 6, 3, 2, 451, 181]

private def seeds : List (List ℕ) := [[1, 5, 25, 150], [1, 5, 30, 150], [1, 5, 30, 180], [1, 6, 30, 150], [1, 6, 30, 180], [1, 6, 36, 180]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bag_eq : ratioBag 6 899 = bag := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem seen : (allSimpleSeeds 6 899 4).all (fun s => decide (s ∈ seeds)) = true := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound0 : seedBudgetBag 6 899 bag [1, 5, 25, 150] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound1 : seedBudgetBag 6 899 bag [1, 5, 30, 150] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound2 : seedBudgetBag 6 899 bag [1, 5, 30, 180] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound3 : seedBudgetBag 6 899 bag [1, 6, 30, 150] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound4 : seedBudgetBag 6 899 bag [1, 6, 30, 180] < 60 := by decide


set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
private theorem bound5 : seedBudgetBag 6 899 bag [1, 6, 36, 180] < 60 := by decide


theorem six_unit_matching_899 (x : Fin 6 → (ZMod 899)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 899 := by
    have hp := Nat.minFac_prime (by decide : 899 ≠ 1)
    have hb := Nat.minFac_dvd 899
    by_contra! hc
    generalize he : Nat.minFac 899 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  intro s hs
  have hh := of_decide_eq_true (List.all_eq_true.mp seen s hs)
  rw [bag_eq]
  simp only [seeds,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound5


#print axioms six_unit_matching_899

end SunDistinctPowers.EightLocal.SeedChecker
