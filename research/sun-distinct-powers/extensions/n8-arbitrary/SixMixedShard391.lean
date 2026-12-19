import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [196, 261, 98, 313, 326, 2, 131, 196, 235, 261, 3, 197, 294, 157, 196, 4, 2, 262, 79, 131, 5, 198, 132, 99, 66, 6, 3, 2, 197, 314]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 391 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 391 4 = [(9, 400), (400, 9)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 391 bag [1, 4, 16, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 391 bag [1, 4, 20, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 391 bag [1, 4, 20, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 391 bag [1, 4, 98, 137] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 391 bag [1, 4, 137, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 391 bag [1, 4, 137, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 391 bag [1, 4, 137, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 391 bag [1, 4, 157, 266] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 391 bag [1, 4, 266, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 391 bag [1, 5, 20, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 391 bag [1, 5, 20, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 391 bag [1, 5, 25, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 391 bag [1, 5, 98, 137] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 391 bag [1, 5, 98, 269] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 391 bag [1, 5, 137, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 391 bag [1, 5, 137, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 391 bag [1, 5, 137, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 391 bag [1, 5, 269, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 391 bag [1, 98, 132, 137] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 391 bag [1, 98, 132, 176] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 391 bag [1, 98, 132, 220] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 391 bag [1, 98, 132, 269] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 391 bag [1, 98, 137, 262] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 391 bag [1, 98, 176, 262] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 391 bag [1, 132, 137, 157] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 391 bag [1, 132, 137, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 391 bag [1, 132, 137, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 391 bag [1, 132, 176, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 391 bag [1, 132, 269, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 391 bag [1, 137, 157, 262] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 391 bag [1, 137, 262, 294] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 391 bag [1, 137, 262, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 391 bag [1, 157, 262, 266] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 391 bag [1, 176, 262, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 391 bag [1, 219, 262, 313] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 391 bag [1, 262, 266, 313] < 60 := by decide

private def s9_400 : List (List ℕ) := [[1, 4, 16, 157], [1, 4, 20, 157], [1, 4, 20, 294], [1, 4, 98, 137], [1, 4, 137, 157], [1, 4, 137, 294], [1, 4, 137, 313], [1, 4, 157, 266], [1, 4, 266, 313], [1, 5, 20, 157], [1, 5, 20, 294], [1, 5, 25, 294], [1, 5, 98, 137], [1, 5, 98, 269], [1, 5, 137, 157], [1, 5, 137, 294], [1, 5, 137, 313], [1, 5, 269, 294], [1, 98, 132, 137], [1, 98, 132, 176], [1, 98, 132, 220], [1, 98, 132, 269], [1, 98, 137, 262], [1, 98, 176, 262], [1, 132, 137, 157], [1, 132, 137, 294], [1, 132, 137, 313], [1, 132, 176, 313], [1, 132, 269, 294], [1, 137, 157, 262], [1, 137, 262, 294], [1, 137, 262, 313], [1, 157, 262, 266], [1, 176, 262, 313], [1, 219, 262, 313], [1, 262, 266, 313]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s9_400_checked : (simpleSeedsPair 6 391 4 (9, 400)).all (fun s => decide (s ∈ s9_400)) = true := by decide

private theorem s9_400_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 391 4 (9, 400)) :
    seedBudgetBag 6 391 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s9_400_checked s hs)
  simp only [s9_400,List.mem_cons,List.not_mem_nil,or_false] at h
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

private def s400_9 : List (List ℕ) := [[1, 4, 16, 157], [1, 4, 20, 157], [1, 4, 20, 294], [1, 4, 98, 137], [1, 4, 137, 157], [1, 4, 137, 294], [1, 4, 137, 313], [1, 4, 157, 266], [1, 4, 266, 313], [1, 5, 20, 157], [1, 5, 20, 294], [1, 5, 25, 294], [1, 5, 98, 137], [1, 5, 98, 269], [1, 5, 137, 157], [1, 5, 137, 294], [1, 5, 137, 313], [1, 5, 269, 294], [1, 98, 132, 137], [1, 98, 132, 176], [1, 98, 132, 220], [1, 98, 132, 269], [1, 98, 137, 262], [1, 98, 176, 262], [1, 132, 137, 157], [1, 132, 137, 294], [1, 132, 137, 313], [1, 132, 176, 313], [1, 132, 269, 294], [1, 137, 157, 262], [1, 137, 262, 294], [1, 137, 262, 313], [1, 157, 262, 266], [1, 176, 262, 313], [1, 219, 262, 313], [1, 262, 266, 313]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s400_9_checked : (simpleSeedsPair 6 391 4 (400, 9)).all (fun s => decide (s ∈ s400_9)) = true := by decide

private theorem s400_9_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 391 4 (400, 9)) :
    seedBudgetBag 6 391 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s400_9_checked s hs)
  simp only [s400_9,List.mem_cons,List.not_mem_nil,or_false] at h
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

theorem six_unit_matching_391 (x : Fin 6 → (ZMod 391)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 391 := by
    have hp := Nat.minFac_prime (by decide : 391 ≠ 1)
    have hb := Nat.minFac_dvd 391
    by_contra! hc
    generalize he : Nat.minFac 391 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact s9_400_budget
  · exact s400_9_budget


#print axioms six_unit_matching_391

end SunDistinctPowers.EightLocal.SeedChecker
