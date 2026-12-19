import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [124, 165, 62, 99, 206, 2, 83, 124, 198, 165, 3, 125, 186, 50, 124, 4, 2, 166, 149, 83, 5, 126, 84, 63, 42, 6, 3, 2, 125, 100]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 247 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 247 4 = [(3, 250), (6, 500), (9, 256), (9, 750), (128, 375), (250, 3), (375, 128), (256, 9), (256, 750), (500, 6), (750, 9), (750, 256)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 247 bag [1, 2, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 247 bag [1, 2, 10, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 247 bag [1, 2, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 247 bag [1, 4, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 247 bag [1, 4, 10, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 247 bag [1, 4, 16, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 247 bag [1, 4, 20, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 247 bag [1, 4, 20, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 247 bag [1, 4, 20, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 247 bag [1, 4, 20, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 247 bag [1, 4, 62, 170] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 247 bag [1, 4, 89, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 247 bag [1, 4, 89, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 247 bag [1, 4, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 247 bag [1, 4, 170, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 247 bag [1, 5, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 247 bag [1, 5, 10, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 247 bag [1, 5, 20, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 247 bag [1, 5, 20, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 247 bag [1, 5, 20, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 247 bag [1, 5, 20, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 247 bag [1, 5, 25, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 247 bag [1, 5, 25, 62] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 247 bag [1, 5, 25, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 247 bag [1, 5, 25, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 247 bag [1, 5, 25, 124] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 247 bag [1, 5, 25, 125] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 247 bag [1, 5, 25, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 247 bag [1, 5, 25, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 247 bag [1, 5, 30, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 247 bag [1, 5, 50, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 247 bag [1, 5, 50, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 247 bag [1, 5, 62, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 247 bag [1, 5, 62, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 247 bag [1, 5, 62, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 247 bag [1, 5, 89, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 247 bag [1, 5, 89, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 247 bag [1, 5, 99, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 247 bag [1, 5, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 247 bag [1, 5, 99, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 247 bag [1, 5, 99, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 247 bag [1, 5, 124, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 247 bag [1, 5, 136, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 247 bag [1, 5, 173, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 247 bag [1, 5, 173, 206] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 247 bag [1, 6, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 247 bag [1, 6, 10, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 247 bag [1, 6, 30, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound48 : seedBudgetBag 6 247 bag [1, 10, 50, 84] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound49 : seedBudgetBag 6 247 bag [1, 10, 50, 126] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound50 : seedBudgetBag 6 247 bag [1, 10, 84, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound51 : seedBudgetBag 6 247 bag [1, 10, 99, 126] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound52 : seedBudgetBag 6 247 bag [1, 17, 63, 83] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound53 : seedBudgetBag 6 247 bag [1, 17, 63, 149] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound54 : seedBudgetBag 6 247 bag [1, 17, 63, 166] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound55 : seedBudgetBag 6 247 bag [1, 17, 63, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound56 : seedBudgetBag 6 247 bag [1, 34, 63, 149] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound57 : seedBudgetBag 6 247 bag [1, 34, 63, 166] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound58 : seedBudgetBag 6 247 bag [1, 34, 126, 149] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound59 : seedBudgetBag 6 247 bag [1, 34, 126, 166] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound60 : seedBudgetBag 6 247 bag [1, 42, 62, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound61 : seedBudgetBag 6 247 bag [1, 42, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound62 : seedBudgetBag 6 247 bag [1, 42, 99, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound63 : seedBudgetBag 6 247 bag [1, 50, 84, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound64 : seedBudgetBag 6 247 bag [1, 50, 126, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound65 : seedBudgetBag 6 247 bag [1, 62, 84, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound66 : seedBudgetBag 6 247 bag [1, 62, 84, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound67 : seedBudgetBag 6 247 bag [1, 62, 126, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound68 : seedBudgetBag 6 247 bag [1, 62, 126, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound69 : seedBudgetBag 6 247 bag [1, 62, 139, 166] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound70 : seedBudgetBag 6 247 bag [1, 62, 166, 170] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound71 : seedBudgetBag 6 247 bag [1, 63, 109, 149] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound72 : seedBudgetBag 6 247 bag [1, 63, 109, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound73 : seedBudgetBag 6 247 bag [1, 63, 149, 218] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound74 : seedBudgetBag 6 247 bag [1, 83, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound75 : seedBudgetBag 6 247 bag [1, 84, 89, 99] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound76 : seedBudgetBag 6 247 bag [1, 84, 89, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound77 : seedBudgetBag 6 247 bag [1, 84, 99, 140] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound78 : seedBudgetBag 6 247 bag [1, 84, 99, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound79 : seedBudgetBag 6 247 bag [1, 84, 99, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound80 : seedBudgetBag 6 247 bag [1, 84, 99, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound81 : seedBudgetBag 6 247 bag [1, 84, 124, 173] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound82 : seedBudgetBag 6 247 bag [1, 84, 140, 206] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound83 : seedBudgetBag 6 247 bag [1, 84, 173, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound84 : seedBudgetBag 6 247 bag [1, 84, 173, 206] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound85 : seedBudgetBag 6 247 bag [1, 89, 99, 166] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound86 : seedBudgetBag 6 247 bag [1, 89, 166, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound87 : seedBudgetBag 6 247 bag [1, 99, 126, 136] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound88 : seedBudgetBag 6 247 bag [1, 99, 126, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound89 : seedBudgetBag 6 247 bag [1, 99, 126, 210] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound90 : seedBudgetBag 6 247 bag [1, 99, 166, 168] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound91 : seedBudgetBag 6 247 bag [1, 109, 149, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound92 : seedBudgetBag 6 247 bag [1, 109, 186, 198] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound93 : seedBudgetBag 6 247 bag [1, 125, 149, 218] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound94 : seedBudgetBag 6 247 bag [1, 126, 136, 186] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound95 : seedBudgetBag 6 247 bag [1, 126, 149, 218] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound96 : seedBudgetBag 6 247 bag [1, 149, 186, 218] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound97 : seedBudgetBag 6 247 bag [1, 166, 170, 186] < 60 := by decide

private def s3_250 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 25, 50], [1, 5, 25, 99], [1, 5, 25, 124], [1, 5, 25, 125], [1, 5, 99, 168], [1, 5, 99, 173], [1, 5, 124, 173], [1, 83, 99, 168], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 124, 173]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s3_250_checked : (simpleSeedsPair 6 247 4 (3, 250)).all (fun s => decide (s ∈ s3_250)) = true := by decide

private theorem s3_250_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (3, 250)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s3_250_checked s hs)
  simp only [s3_250,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound15
  · exact bound16
  · exact bound21
  · exact bound23
  · exact bound25
  · exact bound26
  · exact bound38
  · exact bound39
  · exact bound41
  · exact bound74
  · exact bound78
  · exact bound79
  · exact bound81

private def s6_500 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 4, 10, 50], [1, 4, 10, 99], [1, 4, 20, 50], [1, 4, 20, 99], [1, 4, 20, 100], [1, 4, 20, 198], [1, 4, 89, 99], [1, 4, 89, 198], [1, 4, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 20, 50], [1, 5, 20, 99], [1, 5, 20, 100], [1, 5, 20, 198], [1, 5, 25, 50], [1, 5, 25, 62], [1, 5, 25, 99], [1, 5, 25, 100], [1, 5, 25, 124], [1, 5, 25, 125], [1, 5, 25, 186], [1, 5, 25, 198], [1, 5, 50, 136], [1, 5, 62, 136], [1, 5, 62, 173], [1, 5, 62, 210], [1, 5, 89, 99], [1, 5, 89, 198], [1, 5, 99, 136], [1, 5, 99, 168], [1, 5, 99, 173], [1, 5, 99, 210], [1, 5, 124, 173], [1, 5, 136, 186], [1, 5, 173, 198], [1, 10, 50, 126], [1, 10, 99, 126], [1, 42, 62, 210], [1, 42, 99, 168], [1, 42, 99, 210], [1, 50, 126, 136], [1, 62, 84, 173], [1, 62, 84, 210], [1, 62, 126, 136], [1, 62, 126, 210], [1, 83, 99, 168], [1, 84, 89, 99], [1, 84, 89, 198], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 99, 210], [1, 84, 124, 173], [1, 84, 173, 198], [1, 89, 99, 166], [1, 89, 166, 198], [1, 99, 126, 136], [1, 99, 126, 168], [1, 99, 126, 210], [1, 99, 166, 168], [1, 126, 136, 186]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s6_500_checked : (simpleSeedsPair 6 247 4 (6, 500)).all (fun s => decide (s ∈ s6_500)) = true := by decide

private theorem s6_500_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (6, 500)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s6_500_checked s hs)
  simp only [s6_500,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound11
  · exact bound12
  · exact bound13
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
  · exact bound30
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
  · exact bound49
  · exact bound51
  · exact bound60
  · exact bound61
  · exact bound62
  · exact bound64
  · exact bound65
  · exact bound66
  · exact bound67
  · exact bound68
  · exact bound74
  · exact bound75
  · exact bound76
  · exact bound78
  · exact bound79
  · exact bound80
  · exact bound81
  · exact bound83
  · exact bound85
  · exact bound86
  · exact bound87
  · exact bound88
  · exact bound89
  · exact bound90
  · exact bound94

private def s9_256 : List (List ℕ) := [[1, 4, 16, 186], [1, 4, 62, 170], [1, 4, 170, 186], [1, 62, 139, 166], [1, 62, 166, 170], [1, 166, 170, 186]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s9_256_checked : (simpleSeedsPair 6 247 4 (9, 256)).all (fun s => decide (s ∈ s9_256)) = true := by decide

private theorem s9_256_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (9, 256)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s9_256_checked s hs)
  simp only [s9_256,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound5
  · exact bound10
  · exact bound14
  · exact bound69
  · exact bound70
  · exact bound97

private def s9_750 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 25, 50], [1, 5, 25, 124], [1, 5, 30, 50], [1, 5, 50, 173], [1, 5, 99, 173], [1, 5, 124, 173], [1, 5, 173, 206], [1, 6, 10, 50], [1, 6, 10, 99], [1, 6, 30, 50], [1, 10, 50, 84], [1, 10, 84, 99], [1, 50, 84, 173], [1, 84, 99, 140], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 124, 173], [1, 84, 140, 206], [1, 84, 173, 206]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s9_750_checked : (simpleSeedsPair 6 247 4 (9, 750)).all (fun s => decide (s ∈ s9_750)) = true := by decide

private theorem s9_750_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (9, 750)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s9_750_checked s hs)
  simp only [s9_750,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound15
  · exact bound16
  · exact bound21
  · exact bound25
  · exact bound29
  · exact bound31
  · exact bound39
  · exact bound41
  · exact bound44
  · exact bound45
  · exact bound46
  · exact bound47
  · exact bound48
  · exact bound50
  · exact bound63
  · exact bound77
  · exact bound78
  · exact bound79
  · exact bound81
  · exact bound82
  · exact bound84

private def s128_375 : List (List ℕ) := [[1, 17, 63, 83], [1, 17, 63, 149], [1, 17, 63, 166], [1, 17, 63, 198], [1, 34, 63, 149], [1, 34, 63, 166], [1, 34, 126, 149], [1, 34, 126, 166], [1, 63, 109, 149], [1, 63, 109, 198], [1, 63, 149, 218], [1, 109, 149, 186], [1, 109, 186, 198], [1, 125, 149, 218], [1, 126, 149, 218], [1, 149, 186, 218]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s128_375_checked : (simpleSeedsPair 6 247 4 (128, 375)).all (fun s => decide (s ∈ s128_375)) = true := by decide

private theorem s128_375_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (128, 375)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s128_375_checked s hs)
  simp only [s128_375,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound52
  · exact bound53
  · exact bound54
  · exact bound55
  · exact bound56
  · exact bound57
  · exact bound58
  · exact bound59
  · exact bound71
  · exact bound72
  · exact bound73
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound95
  · exact bound96

private def s250_3 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 25, 50], [1, 5, 25, 99], [1, 5, 25, 124], [1, 5, 25, 125], [1, 5, 99, 168], [1, 5, 99, 173], [1, 5, 124, 173], [1, 83, 99, 168], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 124, 173]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s250_3_checked : (simpleSeedsPair 6 247 4 (250, 3)).all (fun s => decide (s ∈ s250_3)) = true := by decide

private theorem s250_3_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (250, 3)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s250_3_checked s hs)
  simp only [s250_3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound15
  · exact bound16
  · exact bound21
  · exact bound23
  · exact bound25
  · exact bound26
  · exact bound38
  · exact bound39
  · exact bound41
  · exact bound74
  · exact bound78
  · exact bound79
  · exact bound81

private def s375_128 : List (List ℕ) := [[1, 17, 63, 83], [1, 17, 63, 149], [1, 17, 63, 166], [1, 17, 63, 198], [1, 34, 63, 149], [1, 34, 63, 166], [1, 34, 126, 149], [1, 34, 126, 166], [1, 63, 109, 149], [1, 63, 109, 198], [1, 63, 149, 218], [1, 109, 149, 186], [1, 109, 186, 198], [1, 125, 149, 218], [1, 126, 149, 218], [1, 149, 186, 218]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s375_128_checked : (simpleSeedsPair 6 247 4 (375, 128)).all (fun s => decide (s ∈ s375_128)) = true := by decide

private theorem s375_128_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (375, 128)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s375_128_checked s hs)
  simp only [s375_128,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound52
  · exact bound53
  · exact bound54
  · exact bound55
  · exact bound56
  · exact bound57
  · exact bound58
  · exact bound59
  · exact bound71
  · exact bound72
  · exact bound73
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound95
  · exact bound96

private def s256_9 : List (List ℕ) := [[1, 4, 16, 186], [1, 4, 62, 170], [1, 4, 170, 186], [1, 62, 139, 166], [1, 62, 166, 170], [1, 166, 170, 186]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s256_9_checked : (simpleSeedsPair 6 247 4 (256, 9)).all (fun s => decide (s ∈ s256_9)) = true := by decide

private theorem s256_9_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (256, 9)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s256_9_checked s hs)
  simp only [s256_9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound5
  · exact bound10
  · exact bound14
  · exact bound69
  · exact bound70
  · exact bound97

private def s256_750 : List (List ℕ) := [[1, 17, 63, 83], [1, 17, 63, 149], [1, 63, 149, 218], [1, 125, 149, 218]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s256_750_checked : (simpleSeedsPair 6 247 4 (256, 750)).all (fun s => decide (s ∈ s256_750)) = true := by decide

private theorem s256_750_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (256, 750)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s256_750_checked s hs)
  simp only [s256_750,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact bound52
  · exact bound53
  · exact bound73
  · exact bound93

private def s500_6 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 4, 10, 50], [1, 4, 10, 99], [1, 4, 20, 50], [1, 4, 20, 99], [1, 4, 20, 100], [1, 4, 20, 198], [1, 4, 89, 99], [1, 4, 89, 198], [1, 4, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 20, 50], [1, 5, 20, 99], [1, 5, 20, 100], [1, 5, 20, 198], [1, 5, 25, 50], [1, 5, 25, 62], [1, 5, 25, 99], [1, 5, 25, 100], [1, 5, 25, 124], [1, 5, 25, 125], [1, 5, 25, 186], [1, 5, 25, 198], [1, 5, 50, 136], [1, 5, 62, 136], [1, 5, 62, 173], [1, 5, 62, 210], [1, 5, 89, 99], [1, 5, 89, 198], [1, 5, 99, 136], [1, 5, 99, 168], [1, 5, 99, 173], [1, 5, 99, 210], [1, 5, 124, 173], [1, 5, 136, 186], [1, 5, 173, 198], [1, 10, 50, 126], [1, 10, 99, 126], [1, 42, 62, 210], [1, 42, 99, 168], [1, 42, 99, 210], [1, 50, 126, 136], [1, 62, 84, 173], [1, 62, 84, 210], [1, 62, 126, 136], [1, 62, 126, 210], [1, 83, 99, 168], [1, 84, 89, 99], [1, 84, 89, 198], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 99, 210], [1, 84, 124, 173], [1, 84, 173, 198], [1, 89, 99, 166], [1, 89, 166, 198], [1, 99, 126, 136], [1, 99, 126, 168], [1, 99, 126, 210], [1, 99, 166, 168], [1, 126, 136, 186]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s500_6_checked : (simpleSeedsPair 6 247 4 (500, 6)).all (fun s => decide (s ∈ s500_6)) = true := by decide

private theorem s500_6_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (500, 6)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s500_6_checked s hs)
  simp only [s500_6,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound3
  · exact bound4
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound11
  · exact bound12
  · exact bound13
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
  · exact bound30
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
  · exact bound49
  · exact bound51
  · exact bound60
  · exact bound61
  · exact bound62
  · exact bound64
  · exact bound65
  · exact bound66
  · exact bound67
  · exact bound68
  · exact bound74
  · exact bound75
  · exact bound76
  · exact bound78
  · exact bound79
  · exact bound80
  · exact bound81
  · exact bound83
  · exact bound85
  · exact bound86
  · exact bound87
  · exact bound88
  · exact bound89
  · exact bound90
  · exact bound94

private def s750_9 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 99], [1, 2, 99, 168], [1, 5, 10, 50], [1, 5, 10, 99], [1, 5, 25, 50], [1, 5, 25, 124], [1, 5, 30, 50], [1, 5, 50, 173], [1, 5, 99, 173], [1, 5, 124, 173], [1, 5, 173, 206], [1, 6, 10, 50], [1, 6, 10, 99], [1, 6, 30, 50], [1, 10, 50, 84], [1, 10, 84, 99], [1, 50, 84, 173], [1, 84, 99, 140], [1, 84, 99, 168], [1, 84, 99, 173], [1, 84, 124, 173], [1, 84, 140, 206], [1, 84, 173, 206]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s750_9_checked : (simpleSeedsPair 6 247 4 (750, 9)).all (fun s => decide (s ∈ s750_9)) = true := by decide

private theorem s750_9_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (750, 9)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s750_9_checked s hs)
  simp only [s750_9,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound15
  · exact bound16
  · exact bound21
  · exact bound25
  · exact bound29
  · exact bound31
  · exact bound39
  · exact bound41
  · exact bound44
  · exact bound45
  · exact bound46
  · exact bound47
  · exact bound48
  · exact bound50
  · exact bound63
  · exact bound77
  · exact bound78
  · exact bound79
  · exact bound81
  · exact bound82
  · exact bound84

private def s750_256 : List (List ℕ) := [[1, 17, 63, 83], [1, 17, 63, 149], [1, 63, 149, 218], [1, 125, 149, 218]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s750_256_checked : (simpleSeedsPair 6 247 4 (750, 256)).all (fun s => decide (s ∈ s750_256)) = true := by decide

private theorem s750_256_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 247 4 (750, 256)) :
    seedBudgetBag 6 247 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s750_256_checked s hs)
  simp only [s750_256,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact bound52
  · exact bound53
  · exact bound73
  · exact bound93

theorem six_unit_matching_247 (x : Fin 6 → (ZMod 247)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 247 := by
    have hp := Nat.minFac_prime (by decide : 247 ≠ 1)
    have hb := Nat.minFac_dvd 247
    by_contra! hc
    generalize he : Nat.minFac 247 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s3_250_budget
  · exact s6_500_budget
  · exact s9_256_budget
  · exact s9_750_budget
  · exact s128_375_budget
  · exact s250_3_budget
  · exact s375_128_budget
  · exact s256_9_budget
  · exact s256_750_budget
  · exact s500_6_budget
  · exact s750_9_budget
  · exact s750_256_budget


#print axioms six_unit_matching_247

end SunDistinctPowers.EightLocal.SeedChecker
