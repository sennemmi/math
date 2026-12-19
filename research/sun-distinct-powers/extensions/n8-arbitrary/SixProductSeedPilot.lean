import EightSeedFrequency

namespace SunDistinctPowers.EightLocal.SeedChecker

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem six_product_label_count_1271 : (labelPairs 6 1271 4).length = 12 := by decide

private def bag1271 : List ℕ := [636,424,318,1017,212,2,848,636,763,424,3,637,954,509,636,4,2,425,255,848,5,638,849,319,1060,6,3,2,637,1018]

set_option maxRecDepth 10000 in
theorem ratio_bag_1271 : ratioBag 6 1271 = bag1271 := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem six_shortlist_1271 :
    (shortlistSeeds 6 1271 4).all (fun s => decide (s ∈ ([[1,6,36,1060],[1,212,1018,1024],[1,6,212,1024],[1,1018,1024,1060],[1,212,459,1018],[1,6,1024,1060]] : List (List ℕ)))) = true :=
  by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_1 : seedBudgetBag 6 1271 bag1271 [1,6,36,1060] < 60 := by decide
#print axioms seed_1271_budget_1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_2 : seedBudgetBag 6 1271 bag1271 [1,212,1018,1024] < 60 := by decide
#print axioms seed_1271_budget_2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_3 : seedBudgetBag 6 1271 bag1271 [1,6,212,1024] < 60 := by decide
#print axioms seed_1271_budget_3

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_4 : seedBudgetBag 6 1271 bag1271 [1,1018,1024,1060] < 60 := by decide
#print axioms seed_1271_budget_4

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_5 : seedBudgetBag 6 1271 bag1271 [1,212,459,1018] < 60 := by decide
#print axioms seed_1271_budget_5

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
theorem seed_1271_budget_6 : seedBudgetBag 6 1271 bag1271 [1,6,1024,1060] < 60 := by decide
#print axioms seed_1271_budget_6

#print axioms six_product_label_count_1271
#print axioms ratio_bag_1271
#print axioms six_shortlist_1271
end SunDistinctPowers.EightLocal.SeedChecker
