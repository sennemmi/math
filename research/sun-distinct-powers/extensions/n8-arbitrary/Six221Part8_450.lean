import EightSeedHeadShards

namespace SunDistinctPowers.EightLocal.SeedChecker

private def bag : List ℕ := [111, 74, 166, 177, 37, 2, 148, 111, 133, 74, 3, 112, 56, 89, 111, 4, 2, 75, 45, 148, 5, 113, 149, 167, 185, 6, 3, 2, 112, 178]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem ratio_eq : ratioBag 6 221 = bag := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound0 : seedBudgetBag 6 221 bag [1, 3, 9, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound1 : seedBudgetBag 6 221 bag [1, 3, 9, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound2 : seedBudgetBag 6 221 bag [1, 3, 9, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound3 : seedBudgetBag 6 221 bag [1, 3, 15, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound4 : seedBudgetBag 6 221 bag [1, 3, 15, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound5 : seedBudgetBag 6 221 bag [1, 3, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound6 : seedBudgetBag 6 221 bag [1, 3, 15, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound7 : seedBudgetBag 6 221 bag [1, 3, 15, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound8 : seedBudgetBag 6 221 bag [1, 3, 15, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound9 : seedBudgetBag 6 221 bag [1, 3, 18, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 221 bag [1, 3, 18, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 221 bag [1, 3, 37, 59] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 221 bag [1, 3, 37, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 221 bag [1, 3, 45, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 221 bag [1, 3, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 221 bag [1, 3, 59, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 221 bag [1, 3, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 221 bag [1, 3, 74, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 221 bag [1, 3, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 221 bag [1, 3, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 221 bag [1, 3, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 221 bag [1, 3, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 221 bag [1, 3, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 221 bag [1, 3, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 221 bag [1, 5, 15, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 221 bag [1, 5, 15, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 221 bag [1, 5, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 221 bag [1, 5, 15, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 221 bag [1, 5, 15, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 221 bag [1, 5, 15, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 221 bag [1, 5, 25, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 221 bag [1, 5, 25, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 221 bag [1, 5, 25, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 221 bag [1, 5, 30, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 221 bag [1, 5, 30, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 221 bag [1, 5, 30, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 221 bag [1, 5, 30, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 221 bag [1, 5, 37, 59] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 221 bag [1, 5, 37, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 221 bag [1, 5, 37, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 221 bag [1, 5, 37, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 221 bag [1, 5, 45, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 221 bag [1, 5, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 221 bag [1, 5, 59, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 221 bag [1, 5, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 221 bag [1, 5, 74, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 221 bag [1, 5, 74, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 221 bag [1, 5, 74, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound48 : seedBudgetBag 6 221 bag [1, 5, 75, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound49 : seedBudgetBag 6 221 bag [1, 5, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound50 : seedBudgetBag 6 221 bag [1, 5, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound51 : seedBudgetBag 6 221 bag [1, 5, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound52 : seedBudgetBag 6 221 bag [1, 5, 123, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound53 : seedBudgetBag 6 221 bag [1, 5, 148, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound54 : seedBudgetBag 6 221 bag [1, 6, 9, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound55 : seedBudgetBag 6 221 bag [1, 6, 9, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound56 : seedBudgetBag 6 221 bag [1, 6, 9, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound57 : seedBudgetBag 6 221 bag [1, 6, 15, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound58 : seedBudgetBag 6 221 bag [1, 6, 15, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound59 : seedBudgetBag 6 221 bag [1, 6, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound60 : seedBudgetBag 6 221 bag [1, 6, 15, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound61 : seedBudgetBag 6 221 bag [1, 6, 15, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound62 : seedBudgetBag 6 221 bag [1, 6, 15, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound63 : seedBudgetBag 6 221 bag [1, 6, 18, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound64 : seedBudgetBag 6 221 bag [1, 6, 18, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound65 : seedBudgetBag 6 221 bag [1, 6, 30, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound66 : seedBudgetBag 6 221 bag [1, 6, 30, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound67 : seedBudgetBag 6 221 bag [1, 6, 30, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound68 : seedBudgetBag 6 221 bag [1, 6, 30, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound69 : seedBudgetBag 6 221 bag [1, 6, 74, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound70 : seedBudgetBag 6 221 bag [1, 6, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound71 : seedBudgetBag 6 221 bag [1, 6, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound72 : seedBudgetBag 6 221 bag [1, 6, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound73 : seedBudgetBag 6 221 bag [1, 6, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound74 : seedBudgetBag 6 221 bag [1, 6, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound75 : seedBudgetBag 6 221 bag [1, 9, 45, 112] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound76 : seedBudgetBag 6 221 bag [1, 9, 112, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound77 : seedBudgetBag 6 221 bag [1, 9, 112, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound78 : seedBudgetBag 6 221 bag [1, 15, 45, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound79 : seedBudgetBag 6 221 bag [1, 15, 74, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound80 : seedBudgetBag 6 221 bag [1, 15, 75, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound81 : seedBudgetBag 6 221 bag [1, 15, 113, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound82 : seedBudgetBag 6 221 bag [1, 15, 113, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound83 : seedBudgetBag 6 221 bag [1, 15, 113, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound84 : seedBudgetBag 6 221 bag [1, 37, 56, 59] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound85 : seedBudgetBag 6 221 bag [1, 37, 56, 140] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound86 : seedBudgetBag 6 221 bag [1, 37, 59, 112] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound87 : seedBudgetBag 6 221 bag [1, 37, 59, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound88 : seedBudgetBag 6 221 bag [1, 37, 59, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound89 : seedBudgetBag 6 221 bag [1, 37, 86, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound90 : seedBudgetBag 6 221 bag [1, 37, 86, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound91 : seedBudgetBag 6 221 bag [1, 37, 112, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound92 : seedBudgetBag 6 221 bag [1, 37, 112, 140] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound93 : seedBudgetBag 6 221 bag [1, 37, 113, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound94 : seedBudgetBag 6 221 bag [1, 37, 113, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound95 : seedBudgetBag 6 221 bag [1, 37, 113, 140] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound96 : seedBudgetBag 6 221 bag [1, 37, 113, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound97 : seedBudgetBag 6 221 bag [1, 37, 140, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound98 : seedBudgetBag 6 221 bag [1, 37, 167, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound99 : seedBudgetBag 6 221 bag [1, 45, 112, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound100 : seedBudgetBag 6 221 bag [1, 45, 113, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound101 : seedBudgetBag 6 221 bag [1, 56, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound102 : seedBudgetBag 6 221 bag [1, 56, 59, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound103 : seedBudgetBag 6 221 bag [1, 56, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound104 : seedBudgetBag 6 221 bag [1, 56, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound105 : seedBudgetBag 6 221 bag [1, 56, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound106 : seedBudgetBag 6 221 bag [1, 56, 140, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound107 : seedBudgetBag 6 221 bag [1, 56, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound108 : seedBudgetBag 6 221 bag [1, 59, 74, 112] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound109 : seedBudgetBag 6 221 bag [1, 59, 74, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound110 : seedBudgetBag 6 221 bag [1, 59, 74, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound111 : seedBudgetBag 6 221 bag [1, 59, 112, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound112 : seedBudgetBag 6 221 bag [1, 59, 112, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound113 : seedBudgetBag 6 221 bag [1, 59, 113, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound114 : seedBudgetBag 6 221 bag [1, 59, 113, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound115 : seedBudgetBag 6 221 bag [1, 59, 133, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound116 : seedBudgetBag 6 221 bag [1, 59, 167, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound117 : seedBudgetBag 6 221 bag [1, 74, 86, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound118 : seedBudgetBag 6 221 bag [1, 74, 86, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound119 : seedBudgetBag 6 221 bag [1, 74, 112, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound120 : seedBudgetBag 6 221 bag [1, 74, 113, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound121 : seedBudgetBag 6 221 bag [1, 74, 113, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound122 : seedBudgetBag 6 221 bag [1, 74, 113, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound123 : seedBudgetBag 6 221 bag [1, 74, 118, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound124 : seedBudgetBag 6 221 bag [1, 74, 167, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound125 : seedBudgetBag 6 221 bag [1, 75, 113, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound126 : seedBudgetBag 6 221 bag [1, 112, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound127 : seedBudgetBag 6 221 bag [1, 112, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound128 : seedBudgetBag 6 221 bag [1, 112, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound129 : seedBudgetBag 6 221 bag [1, 112, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound130 : seedBudgetBag 6 221 bag [1, 112, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound131 : seedBudgetBag 6 221 bag [1, 112, 140, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound132 : seedBudgetBag 6 221 bag [1, 112, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound133 : seedBudgetBag 6 221 bag [1, 113, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound134 : seedBudgetBag 6 221 bag [1, 113, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound135 : seedBudgetBag 6 221 bag [1, 113, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound136 : seedBudgetBag 6 221 bag [1, 113, 123, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound137 : seedBudgetBag 6 221 bag [1, 113, 140, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound138 : seedBudgetBag 6 221 bag [1, 113, 148, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound139 : seedBudgetBag 6 221 bag [1, 118, 133, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound140 : seedBudgetBag 6 221 bag [1, 118, 148, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound141 : seedBudgetBag 6 221 bag [1, 118, 167, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound142 : seedBudgetBag 6 221 bag [1, 140, 167, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound143 : seedBudgetBag 6 221 bag [1, 148, 167, 172] < 60 := by decide

private def seeds1 : List (List ℕ) := [[1, 3, 9, 177], [1, 3, 15, 74], [1, 3, 15, 177], [1, 3, 37, 59], [1, 3, 37, 118], [1, 3, 59, 74], [1, 3, 59, 177], [1, 3, 74, 118], [1, 3, 115, 177], [1, 3, 118, 177], [1, 3, 168, 177], [1, 5, 15, 74], [1, 5, 15, 177], [1, 5, 37, 59], [1, 5, 37, 118], [1, 5, 37, 123], [1, 5, 37, 172], [1, 5, 59, 177], [1, 5, 74, 118], [1, 5, 74, 123], [1, 5, 74, 172], [1, 5, 118, 177], [1, 6, 9, 177], [1, 6, 15, 74], [1, 6, 15, 177], [1, 6, 74, 118], [1, 6, 115, 177], [1, 6, 118, 177], [1, 9, 112, 177], [1, 15, 74, 113], [1, 15, 113, 177], [1, 37, 56, 59], [1, 37, 56, 140], [1, 37, 59, 112], [1, 37, 59, 113], [1, 37, 59, 167], [1, 37, 86, 113], [1, 37, 86, 167], [1, 37, 112, 118], [1, 37, 112, 140], [1, 37, 113, 118], [1, 37, 113, 123], [1, 37, 113, 140], [1, 37, 113, 172], [1, 37, 140, 167], [1, 37, 167, 172], [1, 56, 59, 177], [1, 56, 115, 177], [1, 56, 140, 177], [1, 56, 168, 177], [1, 59, 74, 112], [1, 59, 74, 113], [1, 59, 74, 167], [1, 59, 112, 177], [1, 59, 113, 177], [1, 59, 167, 177], [1, 74, 86, 113], [1, 74, 86, 167], [1, 74, 112, 118], [1, 74, 113, 118], [1, 74, 113, 123], [1, 74, 113, 172], [1, 74, 118, 167], [1, 74, 167, 172], [1, 112, 115, 177], [1, 112, 118, 177], [1, 112, 140, 177], [1, 112, 168, 177], [1, 113, 118, 177], [1, 113, 140, 177], [1, 118, 167, 177], [1, 140, 167, 177]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen1 : (simpleSeedsPairHead 6 221 4 (8,450) 1).all (fun s => decide (s ∈ seeds1)) = true := by decide

private theorem budget1 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 1) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen1 s hs)
  simp only [seeds1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound2
  · exact bound4
  · exact bound8
  · exact bound11
  · exact bound12
  · exact bound14
  · exact bound16
  · exact bound17
  · exact bound19
  · exact bound22
  · exact bound23
  · exact bound25
  · exact bound29
  · exact bound37
  · exact bound38
  · exact bound39
  · exact bound40
  · exact bound44
  · exact bound45
  · exact bound46
  · exact bound47
  · exact bound51
  · exact bound56
  · exact bound58
  · exact bound62
  · exact bound69
  · exact bound71
  · exact bound74
  · exact bound77
  · exact bound79
  · exact bound83
  · exact bound84
  · exact bound85
  · exact bound86
  · exact bound87
  · exact bound88
  · exact bound89
  · exact bound90
  · exact bound91
  · exact bound92
  · exact bound93
  · exact bound94
  · exact bound95
  · exact bound96
  · exact bound97
  · exact bound98
  · exact bound103
  · exact bound105
  · exact bound106
  · exact bound107
  · exact bound108
  · exact bound109
  · exact bound110
  · exact bound112
  · exact bound114
  · exact bound116
  · exact bound117
  · exact bound118
  · exact bound119
  · exact bound120
  · exact bound121
  · exact bound122
  · exact bound123
  · exact bound124
  · exact bound127
  · exact bound130
  · exact bound131
  · exact bound132
  · exact bound135
  · exact bound137
  · exact bound141
  · exact bound142

private def seeds2 : List (List ℕ) := [[1, 3, 9, 133], [1, 3, 15, 74], [1, 3, 15, 133], [1, 3, 15, 148], [1, 3, 18, 133], [1, 3, 59, 74], [1, 3, 59, 133], [1, 3, 74, 118], [1, 3, 115, 133], [1, 3, 118, 133], [1, 3, 118, 148], [1, 5, 15, 74], [1, 5, 15, 133], [1, 5, 15, 148], [1, 5, 25, 74], [1, 5, 25, 148], [1, 5, 30, 133], [1, 5, 30, 148], [1, 5, 59, 74], [1, 5, 59, 133], [1, 5, 74, 118], [1, 5, 74, 123], [1, 5, 74, 172], [1, 5, 118, 133], [1, 5, 118, 148], [1, 5, 123, 148], [1, 5, 148, 172], [1, 6, 9, 133], [1, 6, 15, 133], [1, 6, 15, 148], [1, 6, 18, 133], [1, 6, 30, 133], [1, 6, 30, 148], [1, 6, 115, 133], [1, 6, 118, 133], [1, 6, 118, 148], [1, 9, 112, 133], [1, 15, 113, 133], [1, 15, 113, 148], [1, 56, 59, 74], [1, 56, 59, 133], [1, 56, 115, 133], [1, 59, 74, 112], [1, 59, 74, 113], [1, 59, 74, 167], [1, 59, 112, 133], [1, 59, 113, 133], [1, 59, 133, 167], [1, 74, 112, 118], [1, 74, 113, 118], [1, 74, 113, 123], [1, 74, 113, 172], [1, 74, 167, 172], [1, 112, 115, 133], [1, 112, 118, 133], [1, 112, 118, 148], [1, 113, 118, 133], [1, 113, 118, 148], [1, 113, 123, 148], [1, 113, 148, 172], [1, 118, 133, 167], [1, 118, 148, 167], [1, 148, 167, 172]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen2 : (simpleSeedsPairHead 6 221 4 (8,450) 2).all (fun s => decide (s ∈ seeds2)) = true := by decide

private theorem budget2 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 2) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen2 s hs)
  simp only [seeds2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound1
  · exact bound4
  · exact bound6
  · exact bound7
  · exact bound10
  · exact bound14
  · exact bound15
  · exact bound17
  · exact bound18
  · exact bound20
  · exact bound21
  · exact bound25
  · exact bound27
  · exact bound28
  · exact bound30
  · exact bound32
  · exact bound35
  · exact bound36
  · exact bound42
  · exact bound43
  · exact bound45
  · exact bound46
  · exact bound47
  · exact bound49
  · exact bound50
  · exact bound52
  · exact bound53
  · exact bound55
  · exact bound60
  · exact bound61
  · exact bound64
  · exact bound67
  · exact bound68
  · exact bound70
  · exact bound72
  · exact bound73
  · exact bound76
  · exact bound81
  · exact bound82
  · exact bound101
  · exact bound102
  · exact bound104
  · exact bound108
  · exact bound109
  · exact bound110
  · exact bound111
  · exact bound113
  · exact bound115
  · exact bound119
  · exact bound120
  · exact bound121
  · exact bound122
  · exact bound124
  · exact bound126
  · exact bound128
  · exact bound129
  · exact bound133
  · exact bound134
  · exact bound136
  · exact bound138
  · exact bound139
  · exact bound140
  · exact bound143

private def seeds3 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen3 : (simpleSeedsPairHead 6 221 4 (8,450) 3).all (fun s => decide (s ∈ seeds3)) = true := by decide

private theorem budget3 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 3) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen3 s hs)
  simp only [seeds3,List.mem_cons,List.not_mem_nil,or_false] at h

private def seeds4 : List (List ℕ) := [[1, 3, 9, 45], [1, 3, 15, 45], [1, 3, 15, 75], [1, 3, 15, 148], [1, 3, 18, 45], [1, 3, 45, 118], [1, 3, 118, 148], [1, 5, 15, 45], [1, 5, 15, 75], [1, 5, 15, 148], [1, 5, 25, 75], [1, 5, 25, 148], [1, 5, 30, 45], [1, 5, 30, 75], [1, 5, 45, 118], [1, 5, 75, 123], [1, 5, 118, 148], [1, 5, 123, 148], [1, 6, 9, 45], [1, 6, 15, 45], [1, 6, 15, 75], [1, 6, 18, 45], [1, 6, 30, 45], [1, 6, 30, 75], [1, 9, 45, 112], [1, 15, 45, 113], [1, 15, 75, 113], [1, 45, 112, 118], [1, 45, 113, 118], [1, 75, 113, 123], [1, 112, 118, 148], [1, 113, 118, 148], [1, 113, 123, 148]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen4 : (simpleSeedsPairHead 6 221 4 (8,450) 4).all (fun s => decide (s ∈ seeds4)) = true := by decide

private theorem budget4 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 4) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen4 s hs)
  simp only [seeds4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound3
  · exact bound5
  · exact bound7
  · exact bound9
  · exact bound13
  · exact bound21
  · exact bound24
  · exact bound26
  · exact bound28
  · exact bound31
  · exact bound32
  · exact bound33
  · exact bound34
  · exact bound41
  · exact bound48
  · exact bound50
  · exact bound52
  · exact bound54
  · exact bound57
  · exact bound59
  · exact bound63
  · exact bound65
  · exact bound66
  · exact bound75
  · exact bound78
  · exact bound80
  · exact bound99
  · exact bound100
  · exact bound125
  · exact bound129
  · exact bound134
  · exact bound136

private def seeds5 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen5 : (simpleSeedsPairHead 6 221 4 (8,450) 5).all (fun s => decide (s ∈ seeds5)) = true := by decide

private theorem budget5 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 5) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen5 s hs)
  simp only [seeds5,List.mem_cons,List.not_mem_nil,or_false] at h

private def seeds6 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen6 : (simpleSeedsPairHead 6 221 4 (8,450) 6).all (fun s => decide (s ∈ seeds6)) = true := by decide

private theorem budget6 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (8,450) 6) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen6 s hs)
  simp only [seeds6,List.mem_cons,List.not_mem_nil,or_false] at h

theorem bound_221_8_450 (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 221 4 (8,450)) :
    seedBudgetBag 6 221 (ratioBag 6 221) s < 60 := by
  rw [ratio_eq]
  obtain ⟨h,hh,hs'⟩ := simple_seed_exists_head (8,450) hs
  have hmem : h ∈ ([1,2,3,4,5,6] : List ℕ) := hh
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact budget1 s hs'
  · exact budget2 s hs'
  · exact budget3 s hs'
  · exact budget4 s hs'
  · exact budget5 s hs'
  · exact budget6 s hs'


end SunDistinctPowers.EightLocal.SeedChecker
