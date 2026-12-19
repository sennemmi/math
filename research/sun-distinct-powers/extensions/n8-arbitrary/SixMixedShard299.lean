import EightSeedShardCertificate

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [150, 100, 75, 60, 50, 2, 200, 150, 120, 100, 3, 151, 225, 180, 150, 4, 2, 101, 240, 200, 5, 152, 201, 76, 250, 6, 3, 2, 151, 61]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 299 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem pairs_eq : productPairs 6 299 4 = [(1, 300), (2, 600), (3, 900), (25, 324), (50, 648), (27, 625), (100, 1296), (300, 1), (324, 25), (648, 50), (600, 2), (625, 27), (900, 3), (1296, 100)] := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 299 bag [1, 2, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 299 bag [1, 2, 10, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 299 bag [1, 2, 12, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 299 bag [1, 3, 9, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 299 bag [1, 3, 12, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 299 bag [1, 3, 15, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 299 bag [1, 3, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 299 bag [1, 3, 18, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 299 bag [1, 3, 18, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 299 bag [1, 3, 50, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 299 bag [1, 3, 50, 241] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 299 bag [1, 3, 100, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 299 bag [1, 3, 183, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 299 bag [1, 3, 183, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 299 bag [1, 3, 241, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 299 bag [1, 4, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 299 bag [1, 4, 10, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 299 bag [1, 4, 12, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 299 bag [1, 4, 20, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 299 bag [1, 4, 20, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 299 bag [1, 4, 20, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 299 bag [1, 4, 20, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 299 bag [1, 4, 24, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 299 bag [1, 4, 24, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 299 bag [1, 5, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 299 bag [1, 5, 10, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 299 bag [1, 5, 15, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 299 bag [1, 5, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 299 bag [1, 5, 20, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 299 bag [1, 5, 20, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 299 bag [1, 5, 20, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 299 bag [1, 5, 20, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 299 bag [1, 5, 25, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 299 bag [1, 5, 25, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 299 bag [1, 5, 25, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 299 bag [1, 5, 25, 150] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 299 bag [1, 5, 30, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 299 bag [1, 5, 30, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 299 bag [1, 5, 30, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 299 bag [1, 5, 30, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 299 bag [1, 5, 30, 150] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 299 bag [1, 5, 30, 180] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 299 bag [1, 5, 50, 108] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 299 bag [1, 5, 50, 162] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 299 bag [1, 5, 75, 162] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 299 bag [1, 5, 108, 180] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 299 bag [1, 6, 9, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 299 bag [1, 6, 10, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound48 : seedBudgetBag 6 299 bag [1, 6, 10, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound49 : seedBudgetBag 6 299 bag [1, 6, 12, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound50 : seedBudgetBag 6 299 bag [1, 6, 15, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound51 : seedBudgetBag 6 299 bag [1, 6, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound52 : seedBudgetBag 6 299 bag [1, 6, 18, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound53 : seedBudgetBag 6 299 bag [1, 6, 18, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound54 : seedBudgetBag 6 299 bag [1, 6, 24, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound55 : seedBudgetBag 6 299 bag [1, 6, 24, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound56 : seedBudgetBag 6 299 bag [1, 6, 30, 50] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound57 : seedBudgetBag 6 299 bag [1, 6, 30, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound58 : seedBudgetBag 6 299 bag [1, 6, 30, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound59 : seedBudgetBag 6 299 bag [1, 6, 30, 120] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound60 : seedBudgetBag 6 299 bag [1, 6, 30, 150] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound61 : seedBudgetBag 6 299 bag [1, 6, 30, 180] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound62 : seedBudgetBag 6 299 bag [1, 6, 36, 60] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound63 : seedBudgetBag 6 299 bag [1, 6, 36, 180] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound64 : seedBudgetBag 6 299 bag [1, 6, 36, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound65 : seedBudgetBag 6 299 bag [1, 6, 50, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound66 : seedBudgetBag 6 299 bag [1, 6, 67, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound67 : seedBudgetBag 6 299 bag [1, 6, 67, 200] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound68 : seedBudgetBag 6 299 bag [1, 6, 67, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound69 : seedBudgetBag 6 299 bag [1, 6, 67, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound70 : seedBudgetBag 6 299 bag [1, 6, 100, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound71 : seedBudgetBag 6 299 bag [1, 6, 183, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound72 : seedBudgetBag 6 299 bag [1, 6, 183, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound73 : seedBudgetBag 6 299 bag [1, 9, 151, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound74 : seedBudgetBag 6 299 bag [1, 10, 50, 152] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound75 : seedBudgetBag 6 299 bag [1, 10, 50, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound76 : seedBudgetBag 6 299 bag [1, 10, 60, 152] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound77 : seedBudgetBag 6 299 bag [1, 10, 60, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound78 : seedBudgetBag 6 299 bag [1, 15, 60, 152] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound79 : seedBudgetBag 6 299 bag [1, 15, 75, 152] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound80 : seedBudgetBag 6 299 bag [1, 36, 60, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound81 : seedBudgetBag 6 299 bag [1, 36, 180, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound82 : seedBudgetBag 6 299 bag [1, 50, 61, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound83 : seedBudgetBag 6 299 bag [1, 50, 61, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound84 : seedBudgetBag 6 299 bag [1, 50, 61, 216] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound85 : seedBudgetBag 6 299 bag [1, 50, 61, 241] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound86 : seedBudgetBag 6 299 bag [1, 50, 108, 180] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound87 : seedBudgetBag 6 299 bag [1, 50, 108, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound88 : seedBudgetBag 6 299 bag [1, 50, 151, 241] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound89 : seedBudgetBag 6 299 bag [1, 50, 152, 162] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound90 : seedBudgetBag 6 299 bag [1, 50, 180, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound91 : seedBudgetBag 6 299 bag [1, 50, 180, 216] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound92 : seedBudgetBag 6 299 bag [1, 50, 180, 241] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound93 : seedBudgetBag 6 299 bag [1, 61, 67, 100] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound94 : seedBudgetBag 6 299 bag [1, 61, 67, 200] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound95 : seedBudgetBag 6 299 bag [1, 61, 67, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound96 : seedBudgetBag 6 299 bag [1, 61, 67, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound97 : seedBudgetBag 6 299 bag [1, 61, 100, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound98 : seedBudgetBag 6 299 bag [1, 61, 100, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound99 : seedBudgetBag 6 299 bag [1, 61, 100, 216] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound100 : seedBudgetBag 6 299 bag [1, 61, 133, 200] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound101 : seedBudgetBag 6 299 bag [1, 61, 183, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound102 : seedBudgetBag 6 299 bag [1, 61, 183, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound103 : seedBudgetBag 6 299 bag [1, 61, 241, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound104 : seedBudgetBag 6 299 bag [1, 75, 152, 162] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound105 : seedBudgetBag 6 299 bag [1, 100, 180, 183] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound106 : seedBudgetBag 6 299 bag [1, 100, 180, 216] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound107 : seedBudgetBag 6 299 bag [1, 108, 180, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound108 : seedBudgetBag 6 299 bag [1, 151, 241, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound109 : seedBudgetBag 6 299 bag [1, 180, 183, 201] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound110 : seedBudgetBag 6 299 bag [1, 180, 183, 250] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound111 : seedBudgetBag 6 299 bag [1, 180, 241, 250] < 60 := by decide

private def s1_300 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 3, 12, 60], [1, 3, 15, 60], [1, 3, 15, 75], [1, 4, 12, 60], [1, 4, 20, 60], [1, 4, 20, 100], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 15, 60], [1, 5, 15, 75], [1, 5, 20, 60], [1, 5, 20, 100], [1, 5, 25, 50], [1, 5, 25, 75], [1, 5, 25, 100], [1, 5, 25, 150], [1, 5, 30, 60], [1, 5, 30, 150], [1, 6, 12, 60], [1, 6, 30, 60], [1, 6, 30, 150]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s1_300_checked : (simpleSeedsPair 6 299 4 (1, 300)).all (fun s => decide (s ∈ s1_300)) = true := by decide

private theorem s1_300_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (1, 300)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s1_300_checked s hs)
  simp only [s1_300,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound17
  · exact bound19
  · exact bound20
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound29
  · exact bound30
  · exact bound32
  · exact bound33
  · exact bound34
  · exact bound35
  · exact bound37
  · exact bound40
  · exact bound49
  · exact bound57
  · exact bound60

private def s2_600 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 3, 12, 60], [1, 3, 15, 60], [1, 3, 15, 75], [1, 4, 10, 50], [1, 4, 10, 60], [1, 4, 12, 60], [1, 4, 20, 50], [1, 4, 20, 60], [1, 4, 20, 100], [1, 4, 20, 120], [1, 4, 24, 60], [1, 4, 24, 120], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 15, 60], [1, 5, 15, 75], [1, 5, 20, 50], [1, 5, 20, 60], [1, 5, 20, 100], [1, 5, 20, 120], [1, 5, 25, 50], [1, 5, 25, 75], [1, 5, 25, 100], [1, 5, 25, 150], [1, 5, 30, 60], [1, 5, 30, 75], [1, 5, 30, 120], [1, 5, 30, 150], [1, 5, 50, 162], [1, 5, 75, 162], [1, 6, 12, 60], [1, 6, 15, 60], [1, 6, 15, 75], [1, 6, 24, 60], [1, 6, 24, 120], [1, 6, 30, 60], [1, 6, 30, 75], [1, 6, 30, 120], [1, 6, 30, 150], [1, 10, 50, 152], [1, 10, 60, 152], [1, 15, 60, 152], [1, 15, 75, 152], [1, 50, 152, 162], [1, 75, 152, 162]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s2_600_checked : (simpleSeedsPair 6 299 4 (2, 600)).all (fun s => decide (s ∈ s2_600)) = true := by decide

private theorem s2_600_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (2, 600)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s2_600_checked s hs)
  simp only [s2_600,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound4
  · exact bound5
  · exact bound6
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
  · exact bound37
  · exact bound38
  · exact bound39
  · exact bound40
  · exact bound43
  · exact bound44
  · exact bound49
  · exact bound50
  · exact bound51
  · exact bound54
  · exact bound55
  · exact bound57
  · exact bound58
  · exact bound59
  · exact bound60
  · exact bound74
  · exact bound76
  · exact bound78
  · exact bound79
  · exact bound89
  · exact bound104

private def s3_900 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 25, 50], [1, 5, 25, 150], [1, 5, 30, 50], [1, 5, 30, 60], [1, 5, 30, 150], [1, 5, 30, 180], [1, 5, 50, 108], [1, 6, 10, 50], [1, 6, 10, 60], [1, 6, 12, 60], [1, 6, 30, 50], [1, 6, 30, 60], [1, 6, 30, 150], [1, 6, 30, 180], [1, 6, 36, 60], [1, 6, 36, 180], [1, 10, 50, 201], [1, 10, 60, 201], [1, 50, 108, 201]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s3_900_checked : (simpleSeedsPair 6 299 4 (3, 900)).all (fun s => decide (s ∈ s3_900)) = true := by decide

private theorem s3_900_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (3, 900)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s3_900_checked s hs)
  simp only [s3_900,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound24
  · exact bound25
  · exact bound32
  · exact bound35
  · exact bound36
  · exact bound37
  · exact bound40
  · exact bound41
  · exact bound42
  · exact bound47
  · exact bound48
  · exact bound49
  · exact bound56
  · exact bound57
  · exact bound60
  · exact bound61
  · exact bound62
  · exact bound63
  · exact bound75
  · exact bound77
  · exact bound87

private def s25_324 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 18, 201], [1, 3, 18, 250], [1, 3, 50, 183], [1, 3, 50, 241], [1, 3, 100, 183], [1, 3, 183, 201], [1, 3, 183, 250], [1, 3, 241, 250], [1, 6, 18, 201], [1, 6, 18, 250], [1, 6, 36, 201], [1, 6, 50, 183], [1, 6, 67, 100], [1, 6, 67, 201], [1, 6, 100, 183], [1, 6, 183, 201], [1, 6, 183, 250], [1, 50, 61, 183], [1, 50, 61, 216], [1, 50, 108, 180], [1, 50, 180, 183], [1, 50, 180, 216], [1, 50, 180, 241], [1, 61, 67, 100], [1, 61, 67, 201], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 100, 216], [1, 61, 183, 201], [1, 61, 183, 250], [1, 100, 180, 183], [1, 100, 180, 216], [1, 180, 183, 201], [1, 180, 183, 250], [1, 180, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s25_324_checked : (simpleSeedsPair 6 299 4 (25, 324)).all (fun s => decide (s ∈ s25_324)) = true := by decide

private theorem s25_324_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (25, 324)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s25_324_checked s hs)
  simp only [s25_324,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound52
  · exact bound53
  · exact bound64
  · exact bound65
  · exact bound66
  · exact bound68
  · exact bound70
  · exact bound71
  · exact bound72
  · exact bound83
  · exact bound84
  · exact bound86
  · exact bound90
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound95
  · exact bound97
  · exact bound98
  · exact bound99
  · exact bound101
  · exact bound102
  · exact bound105
  · exact bound106
  · exact bound109
  · exact bound110
  · exact bound111

private def s50_648 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 18, 201], [1, 3, 18, 250], [1, 3, 50, 183], [1, 3, 50, 241], [1, 3, 100, 183], [1, 3, 183, 201], [1, 3, 183, 250], [1, 3, 241, 250], [1, 6, 9, 250], [1, 6, 18, 201], [1, 6, 18, 250], [1, 6, 67, 100], [1, 6, 67, 200], [1, 6, 67, 201], [1, 6, 67, 250], [1, 6, 100, 183], [1, 6, 183, 250], [1, 9, 151, 250], [1, 50, 61, 133], [1, 50, 61, 183], [1, 50, 61, 216], [1, 50, 61, 241], [1, 50, 151, 241], [1, 50, 180, 216], [1, 50, 180, 241], [1, 61, 67, 100], [1, 61, 67, 200], [1, 61, 67, 201], [1, 61, 67, 250], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 100, 216], [1, 61, 133, 200], [1, 61, 183, 201], [1, 61, 183, 250], [1, 61, 241, 250], [1, 100, 180, 183], [1, 100, 180, 216], [1, 151, 241, 250], [1, 180, 183, 250], [1, 180, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s50_648_checked : (simpleSeedsPair 6 299 4 (50, 648)).all (fun s => decide (s ∈ s50_648)) = true := by decide

private theorem s50_648_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (50, 648)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s50_648_checked s hs)
  simp only [s50_648,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound46
  · exact bound52
  · exact bound53
  · exact bound66
  · exact bound67
  · exact bound68
  · exact bound69
  · exact bound70
  · exact bound72
  · exact bound73
  · exact bound82
  · exact bound83
  · exact bound84
  · exact bound85
  · exact bound88
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound94
  · exact bound95
  · exact bound96
  · exact bound97
  · exact bound98
  · exact bound99
  · exact bound100
  · exact bound101
  · exact bound102
  · exact bound103
  · exact bound105
  · exact bound106
  · exact bound108
  · exact bound110
  · exact bound111

private def s27_625 : List (List ℕ) := [[1, 5, 108, 180], [1, 36, 60, 201], [1, 36, 180, 201], [1, 108, 180, 201]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s27_625_checked : (simpleSeedsPair 6 299 4 (27, 625)).all (fun s => decide (s ∈ s27_625)) = true := by decide

private theorem s27_625_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (27, 625)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s27_625_checked s hs)
  simp only [s27_625,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact bound45
  · exact bound80
  · exact bound81
  · exact bound107

private def s100_1296 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 100, 183], [1, 3, 183, 250], [1, 6, 9, 250], [1, 6, 67, 200], [1, 6, 67, 250], [1, 9, 151, 250], [1, 50, 61, 133], [1, 50, 61, 241], [1, 50, 151, 241], [1, 61, 67, 200], [1, 61, 67, 250], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 133, 200], [1, 61, 183, 250], [1, 61, 241, 250], [1, 151, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s100_1296_checked : (simpleSeedsPair 6 299 4 (100, 1296)).all (fun s => decide (s ∈ s100_1296)) = true := by decide

private theorem s100_1296_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (100, 1296)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s100_1296_checked s hs)
  simp only [s100_1296,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound11
  · exact bound13
  · exact bound46
  · exact bound67
  · exact bound69
  · exact bound73
  · exact bound82
  · exact bound85
  · exact bound88
  · exact bound94
  · exact bound96
  · exact bound97
  · exact bound98
  · exact bound100
  · exact bound102
  · exact bound103
  · exact bound108

private def s300_1 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 3, 12, 60], [1, 3, 15, 60], [1, 3, 15, 75], [1, 4, 12, 60], [1, 4, 20, 60], [1, 4, 20, 100], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 15, 60], [1, 5, 15, 75], [1, 5, 20, 60], [1, 5, 20, 100], [1, 5, 25, 50], [1, 5, 25, 75], [1, 5, 25, 100], [1, 5, 25, 150], [1, 5, 30, 60], [1, 5, 30, 150], [1, 6, 12, 60], [1, 6, 30, 60], [1, 6, 30, 150]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s300_1_checked : (simpleSeedsPair 6 299 4 (300, 1)).all (fun s => decide (s ∈ s300_1)) = true := by decide

private theorem s300_1_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (300, 1)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s300_1_checked s hs)
  simp only [s300_1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound4
  · exact bound5
  · exact bound6
  · exact bound17
  · exact bound19
  · exact bound20
  · exact bound24
  · exact bound25
  · exact bound26
  · exact bound27
  · exact bound29
  · exact bound30
  · exact bound32
  · exact bound33
  · exact bound34
  · exact bound35
  · exact bound37
  · exact bound40
  · exact bound49
  · exact bound57
  · exact bound60

private def s324_25 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 18, 201], [1, 3, 18, 250], [1, 3, 50, 183], [1, 3, 50, 241], [1, 3, 100, 183], [1, 3, 183, 201], [1, 3, 183, 250], [1, 3, 241, 250], [1, 6, 18, 201], [1, 6, 18, 250], [1, 6, 36, 201], [1, 6, 50, 183], [1, 6, 67, 100], [1, 6, 67, 201], [1, 6, 100, 183], [1, 6, 183, 201], [1, 6, 183, 250], [1, 50, 61, 183], [1, 50, 61, 216], [1, 50, 108, 180], [1, 50, 180, 183], [1, 50, 180, 216], [1, 50, 180, 241], [1, 61, 67, 100], [1, 61, 67, 201], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 100, 216], [1, 61, 183, 201], [1, 61, 183, 250], [1, 100, 180, 183], [1, 100, 180, 216], [1, 180, 183, 201], [1, 180, 183, 250], [1, 180, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s324_25_checked : (simpleSeedsPair 6 299 4 (324, 25)).all (fun s => decide (s ∈ s324_25)) = true := by decide

private theorem s324_25_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (324, 25)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s324_25_checked s hs)
  simp only [s324_25,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound52
  · exact bound53
  · exact bound64
  · exact bound65
  · exact bound66
  · exact bound68
  · exact bound70
  · exact bound71
  · exact bound72
  · exact bound83
  · exact bound84
  · exact bound86
  · exact bound90
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound95
  · exact bound97
  · exact bound98
  · exact bound99
  · exact bound101
  · exact bound102
  · exact bound105
  · exact bound106
  · exact bound109
  · exact bound110
  · exact bound111

private def s648_50 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 18, 201], [1, 3, 18, 250], [1, 3, 50, 183], [1, 3, 50, 241], [1, 3, 100, 183], [1, 3, 183, 201], [1, 3, 183, 250], [1, 3, 241, 250], [1, 6, 9, 250], [1, 6, 18, 201], [1, 6, 18, 250], [1, 6, 67, 100], [1, 6, 67, 200], [1, 6, 67, 201], [1, 6, 67, 250], [1, 6, 100, 183], [1, 6, 183, 250], [1, 9, 151, 250], [1, 50, 61, 133], [1, 50, 61, 183], [1, 50, 61, 216], [1, 50, 61, 241], [1, 50, 151, 241], [1, 50, 180, 216], [1, 50, 180, 241], [1, 61, 67, 100], [1, 61, 67, 200], [1, 61, 67, 201], [1, 61, 67, 250], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 100, 216], [1, 61, 133, 200], [1, 61, 183, 201], [1, 61, 183, 250], [1, 61, 241, 250], [1, 100, 180, 183], [1, 100, 180, 216], [1, 151, 241, 250], [1, 180, 183, 250], [1, 180, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s648_50_checked : (simpleSeedsPair 6 299 4 (648, 50)).all (fun s => decide (s ∈ s648_50)) = true := by decide

private theorem s648_50_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (648, 50)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s648_50_checked s hs)
  simp only [s648_50,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound12
  · exact bound13
  · exact bound14
  · exact bound46
  · exact bound52
  · exact bound53
  · exact bound66
  · exact bound67
  · exact bound68
  · exact bound69
  · exact bound70
  · exact bound72
  · exact bound73
  · exact bound82
  · exact bound83
  · exact bound84
  · exact bound85
  · exact bound88
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound94
  · exact bound95
  · exact bound96
  · exact bound97
  · exact bound98
  · exact bound99
  · exact bound100
  · exact bound101
  · exact bound102
  · exact bound103
  · exact bound105
  · exact bound106
  · exact bound108
  · exact bound110
  · exact bound111

private def s600_2 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 3, 12, 60], [1, 3, 15, 60], [1, 3, 15, 75], [1, 4, 10, 50], [1, 4, 10, 60], [1, 4, 12, 60], [1, 4, 20, 50], [1, 4, 20, 60], [1, 4, 20, 100], [1, 4, 20, 120], [1, 4, 24, 60], [1, 4, 24, 120], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 15, 60], [1, 5, 15, 75], [1, 5, 20, 50], [1, 5, 20, 60], [1, 5, 20, 100], [1, 5, 20, 120], [1, 5, 25, 50], [1, 5, 25, 75], [1, 5, 25, 100], [1, 5, 25, 150], [1, 5, 30, 60], [1, 5, 30, 75], [1, 5, 30, 120], [1, 5, 30, 150], [1, 5, 50, 162], [1, 5, 75, 162], [1, 6, 12, 60], [1, 6, 15, 60], [1, 6, 15, 75], [1, 6, 24, 60], [1, 6, 24, 120], [1, 6, 30, 60], [1, 6, 30, 75], [1, 6, 30, 120], [1, 6, 30, 150], [1, 10, 50, 152], [1, 10, 60, 152], [1, 15, 60, 152], [1, 15, 75, 152], [1, 50, 152, 162], [1, 75, 152, 162]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s600_2_checked : (simpleSeedsPair 6 299 4 (600, 2)).all (fun s => decide (s ∈ s600_2)) = true := by decide

private theorem s600_2_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (600, 2)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s600_2_checked s hs)
  simp only [s600_2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound4
  · exact bound5
  · exact bound6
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
  · exact bound37
  · exact bound38
  · exact bound39
  · exact bound40
  · exact bound43
  · exact bound44
  · exact bound49
  · exact bound50
  · exact bound51
  · exact bound54
  · exact bound55
  · exact bound57
  · exact bound58
  · exact bound59
  · exact bound60
  · exact bound74
  · exact bound76
  · exact bound78
  · exact bound79
  · exact bound89
  · exact bound104

private def s625_27 : List (List ℕ) := [[1, 5, 108, 180], [1, 36, 60, 201], [1, 36, 180, 201], [1, 108, 180, 201]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s625_27_checked : (simpleSeedsPair 6 299 4 (625, 27)).all (fun s => decide (s ∈ s625_27)) = true := by decide

private theorem s625_27_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (625, 27)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s625_27_checked s hs)
  simp only [s625_27,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact bound45
  · exact bound80
  · exact bound81
  · exact bound107

private def s900_3 : List (List ℕ) := [[1, 2, 10, 50], [1, 2, 10, 60], [1, 2, 12, 60], [1, 5, 10, 50], [1, 5, 10, 60], [1, 5, 25, 50], [1, 5, 25, 150], [1, 5, 30, 50], [1, 5, 30, 60], [1, 5, 30, 150], [1, 5, 30, 180], [1, 5, 50, 108], [1, 6, 10, 50], [1, 6, 10, 60], [1, 6, 12, 60], [1, 6, 30, 50], [1, 6, 30, 60], [1, 6, 30, 150], [1, 6, 30, 180], [1, 6, 36, 60], [1, 6, 36, 180], [1, 10, 50, 201], [1, 10, 60, 201], [1, 50, 108, 201]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s900_3_checked : (simpleSeedsPair 6 299 4 (900, 3)).all (fun s => decide (s ∈ s900_3)) = true := by decide

private theorem s900_3_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (900, 3)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s900_3_checked s hs)
  simp only [s900_3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound1
  · exact bound2
  · exact bound24
  · exact bound25
  · exact bound32
  · exact bound35
  · exact bound36
  · exact bound37
  · exact bound40
  · exact bound41
  · exact bound42
  · exact bound47
  · exact bound48
  · exact bound49
  · exact bound56
  · exact bound57
  · exact bound60
  · exact bound61
  · exact bound62
  · exact bound63
  · exact bound75
  · exact bound77
  · exact bound87

private def s1296_100 : List (List ℕ) := [[1, 3, 9, 250], [1, 3, 100, 183], [1, 3, 183, 250], [1, 6, 9, 250], [1, 6, 67, 200], [1, 6, 67, 250], [1, 9, 151, 250], [1, 50, 61, 133], [1, 50, 61, 241], [1, 50, 151, 241], [1, 61, 67, 200], [1, 61, 67, 250], [1, 61, 100, 133], [1, 61, 100, 183], [1, 61, 133, 200], [1, 61, 183, 250], [1, 61, 241, 250], [1, 151, 241, 250]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem s1296_100_checked : (simpleSeedsPair 6 299 4 (1296, 100)).all (fun s => decide (s ∈ s1296_100)) = true := by decide

private theorem s1296_100_budget (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 299 4 (1296, 100)) :
    seedBudgetBag 6 299 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp s1296_100_checked s hs)
  simp only [s1296_100,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound3
  · exact bound11
  · exact bound13
  · exact bound46
  · exact bound67
  · exact bound69
  · exact bound73
  · exact bound82
  · exact bound85
  · exact bound88
  · exact bound94
  · exact bound96
  · exact bound97
  · exact bound98
  · exact bound100
  · exact bound102
  · exact bound103
  · exact bound108

theorem six_unit_matching_299 (x : Fin 6 → (ZMod 299)ˣ)
    (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective (fun i => residueCell x i (σ i)) := by
  have hmin : 9 < Nat.minFac 299 := by
    have hp := Nat.minFac_prime (by decide : 299 ≠ 1)
    have hb := Nat.minFac_dvd 299
    by_contra! hc
    generalize he : Nat.minFac 299 = p at hp hb hc
    have ha := hp.two_le
    interval_cases p <;> revert hb <;> decide
  apply six_unit_matching_of_simple_seed_bound (by decide) hmin _ x hx
  rw [ratio_eq]
  apply certificate_of_pair_checks
  intro p hp
  rw [pairs_eq] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact s1_300_budget
  · exact s2_600_budget
  · exact s3_900_budget
  · exact s25_324_budget
  · exact s50_648_budget
  · exact s27_625_budget
  · exact s100_1296_budget
  · exact s300_1_budget
  · exact s324_25_budget
  · exact s648_50_budget
  · exact s600_2_budget
  · exact s625_27_budget
  · exact s900_3_budget
  · exact s1296_100_budget


#print axioms six_unit_matching_299

end SunDistinctPowers.EightLocal.SeedChecker
