import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [295, 393, 442, 118, 491, 2, 197, 295, 236, 393, 3, 296, 148, 354, 295, 4, 2, 394, 472, 197, 5, 297, 198, 443, 99, 6, 3, 2, 296, 119]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 589 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 589 4 = [(36, 625), (625, 36)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 589 bag [1, 5, 25, 119] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 589 bag [1, 5, 118, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 589 bag [1, 5, 119, 307] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 589 bag [1, 5, 119, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 589 bag [1, 5, 119, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 589 bag [1, 5, 236, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 589 bag [1, 5, 236, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 589 bag [1, 5, 307, 354] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 589 bag [1, 5, 354, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 589 bag [1, 5, 354, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 589 bag [1, 5, 354, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 589 bag [1, 5, 401, 472] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 589 bag [1, 99, 118, 165] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 589 bag [1, 99, 118, 377] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 589 bag [1, 99, 118, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 589 bag [1, 99, 118, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 589 bag [1, 99, 119, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 589 bag [1, 99, 165, 236] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 589 bag [1, 99, 236, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 589 bag [1, 99, 354, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 589 bag [1, 99, 354, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 589 bag [1, 118, 165, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 589 bag [1, 118, 198, 330] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 589 bag [1, 118, 198, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 589 bag [1, 118, 198, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 589 bag [1, 118, 297, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 589 bag [1, 118, 297, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 589 bag [1, 118, 443, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 589 bag [1, 119, 198, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 589 bag [1, 119, 198, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 589 bag [1, 119, 297, 307] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 589 bag [1, 119, 297, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 589 bag [1, 165, 198, 236] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 589 bag [1, 198, 236, 330] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 589 bag [1, 198, 236, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 589 bag [1, 198, 236, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 589 bag [1, 198, 330, 472] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 589 bag [1, 198, 354, 401] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 589 bag [1, 198, 354, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 589 bag [1, 198, 354, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 589 bag [1, 198, 401, 472] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 589 bag [1, 236, 297, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 589 bag [1, 297, 307, 354] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 589 bag [1, 297, 354, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 589 bag [1, 297, 354, 495] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 589 bag [1, 297, 354, 542] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 589 bag [1, 354, 443, 448] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 589 bag [1, 354, 443, 542] < 60 := by decide

private def s36_625 : List (List ℕ) := [[1, 5, 25, 119], [1, 5, 118, 495], [1, 5, 119, 307], [1, 5, 119, 401], [1, 5, 119, 495], [1, 5, 236, 401], [1, 5, 236, 495], [1, 5, 307, 354], [1, 5, 354, 401], [1, 5, 354, 448], [1, 5, 354, 495], [1, 5, 401, 472], [1, 99, 118, 165], [1, 99, 118, 377], [1, 99, 118, 495], [1, 99, 118, 542], [1, 99, 119, 495], [1, 99, 165, 236], [1, 99, 236, 495], [1, 99, 354, 495], [1, 99, 354, 542], [1, 118, 165, 198], [1, 118, 198, 330], [1, 118, 198, 495], [1, 118, 198, 542], [1, 118, 297, 495], [1, 118, 297, 542], [1, 118, 443, 542], [1, 119, 198, 401], [1, 119, 198, 495], [1, 119, 297, 307], [1, 119, 297, 495], [1, 165, 198, 236], [1, 198, 236, 330], [1, 198, 236, 401], [1, 198, 236, 495], [1, 198, 330, 472], [1, 198, 354, 401], [1, 198, 354, 495], [1, 198, 354, 542], [1, 198, 401, 472], [1, 236, 297, 495], [1, 297, 307, 354], [1, 297, 354, 448], [1, 297, 354, 495], [1, 297, 354, 542], [1, 354, 443, 448], [1, 354, 443, 542]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s36_625_checked : (simpleSeedsPair 6 589 4 (36, 625)).all (fun s => decide (s ∈ s36_625)) = true := by decide

private theorem s36_625_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 589 4 (36, 625)) :
    seedBudgetBag 6 589 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s36_625_checked s hs)
  simp only [s36_625,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact bound36
  · exact bound37
  · exact bound38
  · exact bound39
  · exact bound40
  · exact bound41
  · exact bound42
  · exact bound43
  · exact bound44
  · exact bound45
  · exact bound46
  · exact bound47

private def s625_36 : List (List ℕ) := [[1, 5, 25, 119], [1, 5, 118, 495], [1, 5, 119, 307], [1, 5, 119, 401], [1, 5, 119, 495], [1, 5, 236, 401], [1, 5, 236, 495], [1, 5, 307, 354], [1, 5, 354, 401], [1, 5, 354, 448], [1, 5, 354, 495], [1, 5, 401, 472], [1, 99, 118, 165], [1, 99, 118, 377], [1, 99, 118, 495], [1, 99, 118, 542], [1, 99, 119, 495], [1, 99, 165, 236], [1, 99, 236, 495], [1, 99, 354, 495], [1, 99, 354, 542], [1, 118, 165, 198], [1, 118, 198, 330], [1, 118, 198, 495], [1, 118, 198, 542], [1, 118, 297, 495], [1, 118, 297, 542], [1, 118, 443, 542], [1, 119, 198, 401], [1, 119, 198, 495], [1, 119, 297, 307], [1, 119, 297, 495], [1, 165, 198, 236], [1, 198, 236, 330], [1, 198, 236, 401], [1, 198, 236, 495], [1, 198, 330, 472], [1, 198, 354, 401], [1, 198, 354, 495], [1, 198, 354, 542], [1, 198, 401, 472], [1, 236, 297, 495], [1, 297, 307, 354], [1, 297, 354, 448], [1, 297, 354, 495], [1, 297, 354, 542], [1, 354, 443, 448], [1, 354, 443, 542]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s625_36_checked : (simpleSeedsPair 6 589 4 (625, 36)).all (fun s => decide (s ∈ s625_36)) = true := by decide

private theorem s625_36_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 589 4 (625, 36)) :
    seedBudgetBag 6 589 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s625_36_checked s hs)
  simp only [s625_36,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact bound36
  · exact bound37
  · exact bound38
  · exact bound39
  · exact bound40
  · exact bound41
  · exact bound42
  · exact bound43
  · exact bound44
  · exact bound45
  · exact bound46
  · exact bound47

theorem six_unit_matching_589 (x : Fin 6 → (ZMod 589)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 589 := by
    have hp := Nat.minFac_prime (by decide : 589 ≠ 1)
    have hb := Nat.minFac_dvd 589
    by_contra! hc
    generalize he : Nat.minFac 589 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact s36_625_budget
  · exact s625_36_budget


#print axioms six_unit_matching_589

end SunDistinctPowers.EightLocal.SeedChecker
