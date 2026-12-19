import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [241, 321, 361, 385, 401, 2, 161, 241, 289, 321, 3, 242, 121, 193, 241, 4, 2, 322, 97, 161, 5, 243, 162, 362, 81, 6, 3, 2, 242, 386]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 481 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 481 4 = [(144, 625), (625, 144)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 481 bag [1, 5, 97, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 481 bag [1, 5, 367, 386] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 481 bag [1, 5, 386, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 481 bag [1, 81, 97, 135] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 481 bag [1, 81, 97, 308] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 481 bag [1, 81, 97, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 481 bag [1, 81, 97, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 481 bag [1, 81, 135, 289] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 481 bag [1, 81, 193, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 481 bag [1, 81, 193, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 481 bag [1, 81, 289, 308] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 481 bag [1, 81, 289, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 481 bag [1, 81, 289, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 481 bag [1, 81, 308, 385] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 481 bag [1, 81, 385, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 481 bag [1, 81, 386, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 481 bag [1, 81, 386, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 481 bag [1, 81, 386, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 481 bag [1, 97, 135, 162] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 481 bag [1, 97, 162, 270] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 481 bag [1, 97, 162, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 481 bag [1, 97, 162, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 481 bag [1, 97, 243, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 481 bag [1, 97, 243, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 481 bag [1, 97, 362, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 481 bag [1, 135, 162, 289] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 481 bag [1, 162, 193, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 481 bag [1, 162, 289, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 481 bag [1, 162, 386, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 481 bag [1, 162, 386, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 481 bag [1, 193, 212, 362] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 481 bag [1, 193, 243, 424] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 481 bag [1, 193, 243, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 481 bag [1, 193, 362, 424] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 481 bag [1, 193, 362, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 481 bag [1, 193, 362, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 481 bag [1, 243, 289, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 481 bag [1, 243, 367, 386] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 481 bag [1, 243, 386, 405] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 481 bag [1, 243, 386, 424] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 481 bag [1, 243, 386, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 481 bag [1, 289, 362, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 481 bag [1, 289, 362, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 481 bag [1, 362, 367, 386] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 481 bag [1, 362, 385, 462] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 481 bag [1, 362, 386, 424] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 481 bag [1, 362, 386, 443] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 481 bag [1, 362, 386, 462] < 60 := by decide

private def s144_625 : List (List ℕ) := [[1, 5, 97, 405], [1, 5, 367, 386], [1, 5, 386, 405], [1, 81, 97, 135], [1, 81, 97, 308], [1, 81, 97, 405], [1, 81, 97, 443], [1, 81, 135, 289], [1, 81, 193, 443], [1, 81, 193, 462], [1, 81, 289, 308], [1, 81, 289, 443], [1, 81, 289, 462], [1, 81, 308, 385], [1, 81, 385, 462], [1, 81, 386, 405], [1, 81, 386, 443], [1, 81, 386, 462], [1, 97, 135, 162], [1, 97, 162, 270], [1, 97, 162, 405], [1, 97, 162, 443], [1, 97, 243, 405], [1, 97, 243, 443], [1, 97, 362, 443], [1, 135, 162, 289], [1, 162, 193, 443], [1, 162, 289, 443], [1, 162, 386, 405], [1, 162, 386, 443], [1, 193, 212, 362], [1, 193, 243, 424], [1, 193, 243, 443], [1, 193, 362, 424], [1, 193, 362, 443], [1, 193, 362, 462], [1, 243, 289, 443], [1, 243, 367, 386], [1, 243, 386, 405], [1, 243, 386, 424], [1, 243, 386, 443], [1, 289, 362, 443], [1, 289, 362, 462], [1, 362, 367, 386], [1, 362, 385, 462], [1, 362, 386, 424], [1, 362, 386, 443], [1, 362, 386, 462]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s144_625_checked : (simpleSeedsPair 6 481 4 (144, 625)).all (fun s => decide (s ∈ s144_625)) = true := by decide

private theorem s144_625_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 481 4 (144, 625)) :
    seedBudgetBag 6 481 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s144_625_checked s hs)
  simp only [s144_625,List.mem_cons,List.not_mem_nil,or_false] at h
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

private def s625_144 : List (List ℕ) := [[1, 5, 97, 405], [1, 5, 367, 386], [1, 5, 386, 405], [1, 81, 97, 135], [1, 81, 97, 308], [1, 81, 97, 405], [1, 81, 97, 443], [1, 81, 135, 289], [1, 81, 193, 443], [1, 81, 193, 462], [1, 81, 289, 308], [1, 81, 289, 443], [1, 81, 289, 462], [1, 81, 308, 385], [1, 81, 385, 462], [1, 81, 386, 405], [1, 81, 386, 443], [1, 81, 386, 462], [1, 97, 135, 162], [1, 97, 162, 270], [1, 97, 162, 405], [1, 97, 162, 443], [1, 97, 243, 405], [1, 97, 243, 443], [1, 97, 362, 443], [1, 135, 162, 289], [1, 162, 193, 443], [1, 162, 289, 443], [1, 162, 386, 405], [1, 162, 386, 443], [1, 193, 212, 362], [1, 193, 243, 424], [1, 193, 243, 443], [1, 193, 362, 424], [1, 193, 362, 443], [1, 193, 362, 462], [1, 243, 289, 443], [1, 243, 367, 386], [1, 243, 386, 405], [1, 243, 386, 424], [1, 243, 386, 443], [1, 289, 362, 443], [1, 289, 362, 462], [1, 362, 367, 386], [1, 362, 385, 462], [1, 362, 386, 424], [1, 362, 386, 443], [1, 362, 386, 462]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s625_144_checked : (simpleSeedsPair 6 481 4 (625, 144)).all (fun s => decide (s ∈ s625_144)) = true := by decide

private theorem s625_144_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 481 4 (625, 144)) :
    seedBudgetBag 6 481 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s625_144_checked s hs)
  simp only [s625_144,List.mem_cons,List.not_mem_nil,or_false] at h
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

theorem six_unit_matching_481 (x : Fin 6 → (ZMod 481)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 481 := by
    have hp := Nat.minFac_prime (by decide : 481 ≠ 1)
    have hb := Nat.minFac_dvd 481
    by_contra! hc
    generalize he : Nat.minFac 481 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl
  · exact s144_625_budget
  · exact s625_144_budget


#print axioms six_unit_matching_481

end SunDistinctPowers.EightLocal.SeedChecker
