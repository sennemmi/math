import EightSeedShortlistSound
import SixProductSeedPilot

namespace SunDistinctPowers.EightLocal.SeedChecker

def allSimpleSeeds (m d k : ℕ) : List (List ℕ) :=
  ((labelPairs m d k).filterMap fun (a,b) =>
    let s := normalizedVertices m d a b
    if s.Nodup then some (s.foldr insertSeed []) else none).eraseDups

theorem mem_allSimpleSeeds {m d k : ℕ} {a b : List ℕ}
    (h : (a,b) ∈ labelPairs m d k)
    (hn : (normalizedVertices m d a b).Nodup) :
    (normalizedVertices m d a b).foldr insertSeed [] ∈ allSimpleSeeds m d k := by
  unfold allSimpleSeeds
  rw [List.mem_eraseDups]
  exact List.mem_filterMap.mpr ⟨(a,b),h,by simp [hn]⟩

def seeds1271 : List (List ℕ) :=
  [[1,6,36,1060],[1,212,1018,1024],[1,6,212,1024],[1,1018,1024,1060],
    [1,212,459,1018],[1,6,1024,1060]]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem six_all_simple_seeds_1271 :
    (allSimpleSeeds 6 1271 4).all (fun s => decide (s ∈ seeds1271)) = true := by decide

theorem budget_of_mem_seeds1271 {s : List ℕ} (h : s ∈ seeds1271) :
    seedBudgetBag 6 1271 (ratioBag 6 1271) s < 60 := by
  rw [ratio_bag_1271]
  simp only [seeds1271,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact seed_1271_budget_1
  · exact seed_1271_budget_2
  · exact seed_1271_budget_3
  · exact seed_1271_budget_4
  · exact seed_1271_budget_5
  · exact seed_1271_budget_6

#print axioms six_all_simple_seeds_1271
#print axioms budget_of_mem_seeds1271
end SunDistinctPowers.EightLocal.SeedChecker