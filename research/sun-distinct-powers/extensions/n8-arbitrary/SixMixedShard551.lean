import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [276, 184, 138, 441, 92, 2, 368, 276, 331, 184, 3, 277, 414, 221, 276, 4, 2, 185, 111, 368, 5, 278, 369, 139, 460, 6, 3, 2, 277, 442]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 551 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 551 4 = [(25, 576), (576, 25)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 551 bag [1, 4, 16, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 551 bag [1, 4, 24, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 551 bag [1, 4, 24, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 551 bag [1, 4, 92, 115] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 551 bag [1, 4, 92, 444] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 551 bag [1, 4, 115, 138] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 551 bag [1, 4, 115, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 551 bag [1, 4, 115, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 551 bag [1, 4, 444, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 551 bag [1, 6, 24, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 551 bag [1, 6, 24, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 551 bag [1, 6, 36, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 551 bag [1, 6, 92, 115] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 551 bag [1, 6, 115, 138] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 551 bag [1, 6, 115, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 551 bag [1, 6, 115, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 551 bag [1, 6, 138, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 551 bag [1, 6, 139, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 551 bag [1, 23, 92, 111] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 551 bag [1, 23, 92, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 551 bag [1, 23, 111, 138] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 551 bag [1, 23, 138, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 551 bag [1, 92, 111, 115] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 551 bag [1, 92, 111, 199] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 551 bag [1, 92, 111, 444] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 551 bag [1, 92, 115, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 551 bag [1, 111, 115, 138] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 551 bag [1, 111, 115, 139] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 551 bag [1, 111, 115, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 551 bag [1, 111, 444, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 551 bag [1, 115, 138, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 551 bag [1, 115, 139, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 551 bag [1, 115, 442, 460] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 551 bag [1, 138, 310, 442] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 551 bag [1, 138, 442, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 551 bag [1, 139, 442, 448] < 60 := by decide

private def s25_576 : List (List ℕ) := [[1, 4, 16, 460], [1, 4, 24, 139], [1, 4, 24, 460], [1, 4, 92, 115], [1, 4, 92, 444], [1, 4, 115, 138], [1, 4, 115, 139], [1, 4, 115, 460], [1, 4, 444, 460], [1, 6, 24, 139], [1, 6, 24, 460], [1, 6, 36, 139], [1, 6, 92, 115], [1, 6, 115, 138], [1, 6, 115, 139], [1, 6, 115, 460], [1, 6, 138, 448], [1, 6, 139, 448], [1, 23, 92, 111], [1, 23, 92, 442], [1, 23, 111, 138], [1, 23, 138, 442], [1, 92, 111, 115], [1, 92, 111, 199], [1, 92, 111, 444], [1, 92, 115, 442], [1, 111, 115, 138], [1, 111, 115, 139], [1, 111, 115, 460], [1, 111, 444, 460], [1, 115, 138, 442], [1, 115, 139, 442], [1, 115, 442, 460], [1, 138, 310, 442], [1, 138, 442, 448], [1, 139, 442, 448]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s25_576_checked : (simpleSeedsPair 6 551 4 (25, 576)).all (fun s => decide (s ∈ s25_576)) = true := by decide

private theorem s25_576_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 551 4 (25, 576)) :
    seedBudgetBag 6 551 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s25_576_checked s hs)
  simp only [s25_576,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound28
  · exact bound29
  · exact bound30
  · exact bound31
  · exact bound32
  · exact bound33
  · exact bound34
  · exact bound35

private def s576_25 : List (List ℕ) := [[1, 4, 16, 460], [1, 4, 24, 139], [1, 4, 24, 460], [1, 4, 92, 115], [1, 4, 92, 444], [1, 4, 115, 138], [1, 4, 115, 139], [1, 4, 115, 460], [1, 4, 444, 460], [1, 6, 24, 139], [1, 6, 24, 460], [1, 6, 36, 139], [1, 6, 92, 115], [1, 6, 115, 138], [1, 6, 115, 139], [1, 6, 115, 460], [1, 6, 138, 448], [1, 6, 139, 448], [1, 23, 92, 111], [1, 23, 92, 442], [1, 23, 111, 138], [1, 23, 138, 442], [1, 92, 111, 115], [1, 92, 111, 199], [1, 92, 111, 444], [1, 92, 115, 442], [1, 111, 115, 138], [1, 111, 115, 139], [1, 111, 115, 460], [1, 111, 444, 460], [1, 115, 138, 442], [1, 115, 139, 442], [1, 115, 442, 460], [1, 138, 310, 442], [1, 138, 442, 448], [1, 139, 442, 448]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s576_25_checked : (simpleSeedsPair 6 551 4 (576, 25)).all (fun s => decide (s ∈ s576_25)) = true := by decide

private theorem s576_25_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 551 4 (576, 25)) :
    seedBudgetBag 6 551 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s576_25_checked s hs)
  simp only [s576_25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound15
  · exact bound16
  · exact bound17
  · exact bound18
  · exact bound19
  · exact bound20
  · exact bound21
  · exact bound22
  · exact bound23
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound28
  · exact bound29
  · exact bound30
  · exact bound31
  · exact bound32
  · exact bound33
  · exact bound34
  · exact bound35

theorem six_unit_matching_551 (x : Fin 6 → (ZMod 551)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 551 := by
    have hp := Nat.minFac_prime (by decide : 551 ≠ 1)
    have hb := Nat.minFac_dvd 551
    by_contra! hc
    generalize he : Nat.minFac 551 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact s25_576_budget
  · exact s576_25_budget


#print axioms six_unit_matching_551

end SunDistinctPowers.EightLocal.SeedChecker
