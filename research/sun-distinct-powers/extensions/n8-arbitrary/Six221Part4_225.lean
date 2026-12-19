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
private theorem bound9 : seedBudgetBag 6 221 bag [1, 3, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound10 : seedBudgetBag 6 221 bag [1, 3, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound11 : seedBudgetBag 6 221 bag [1, 3, 74, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound12 : seedBudgetBag 6 221 bag [1, 3, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound13 : seedBudgetBag 6 221 bag [1, 3, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound14 : seedBudgetBag 6 221 bag [1, 3, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound15 : seedBudgetBag 6 221 bag [1, 3, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound16 : seedBudgetBag 6 221 bag [1, 3, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound17 : seedBudgetBag 6 221 bag [1, 3, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound18 : seedBudgetBag 6 221 bag [1, 5, 15, 45] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound19 : seedBudgetBag 6 221 bag [1, 5, 15, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound20 : seedBudgetBag 6 221 bag [1, 5, 15, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound21 : seedBudgetBag 6 221 bag [1, 5, 15, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound22 : seedBudgetBag 6 221 bag [1, 5, 15, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound23 : seedBudgetBag 6 221 bag [1, 5, 15, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound24 : seedBudgetBag 6 221 bag [1, 5, 25, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound25 : seedBudgetBag 6 221 bag [1, 5, 25, 75] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound26 : seedBudgetBag 6 221 bag [1, 5, 25, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound27 : seedBudgetBag 6 221 bag [1, 5, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound28 : seedBudgetBag 6 221 bag [1, 5, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound29 : seedBudgetBag 6 221 bag [1, 5, 74, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound30 : seedBudgetBag 6 221 bag [1, 5, 74, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound31 : seedBudgetBag 6 221 bag [1, 5, 74, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound32 : seedBudgetBag 6 221 bag [1, 5, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound33 : seedBudgetBag 6 221 bag [1, 5, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound34 : seedBudgetBag 6 221 bag [1, 5, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound35 : seedBudgetBag 6 221 bag [1, 5, 123, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound36 : seedBudgetBag 6 221 bag [1, 56, 59, 74] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound37 : seedBudgetBag 6 221 bag [1, 56, 59, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound38 : seedBudgetBag 6 221 bag [1, 56, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound39 : seedBudgetBag 6 221 bag [1, 59, 74, 112] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound40 : seedBudgetBag 6 221 bag [1, 59, 74, 113] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound41 : seedBudgetBag 6 221 bag [1, 59, 74, 167] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound42 : seedBudgetBag 6 221 bag [1, 59, 112, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound43 : seedBudgetBag 6 221 bag [1, 59, 113, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound44 : seedBudgetBag 6 221 bag [1, 59, 167, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound45 : seedBudgetBag 6 221 bag [1, 74, 112, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound46 : seedBudgetBag 6 221 bag [1, 74, 113, 118] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound47 : seedBudgetBag 6 221 bag [1, 74, 113, 123] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound48 : seedBudgetBag 6 221 bag [1, 74, 113, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound49 : seedBudgetBag 6 221 bag [1, 74, 167, 172] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound50 : seedBudgetBag 6 221 bag [1, 112, 115, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound51 : seedBudgetBag 6 221 bag [1, 112, 115, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound52 : seedBudgetBag 6 221 bag [1, 112, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound53 : seedBudgetBag 6 221 bag [1, 112, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound54 : seedBudgetBag 6 221 bag [1, 112, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound55 : seedBudgetBag 6 221 bag [1, 112, 168, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound56 : seedBudgetBag 6 221 bag [1, 113, 118, 133] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound57 : seedBudgetBag 6 221 bag [1, 113, 118, 148] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound58 : seedBudgetBag 6 221 bag [1, 113, 118, 177] < 60 := by decide

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem bound59 : seedBudgetBag 6 221 bag [1, 113, 123, 148] < 60 := by decide

private def seeds1 : List (List ℕ) := [[1, 3, 9, 177], [1, 3, 15, 74], [1, 3, 15, 177], [1, 3, 59, 74], [1, 3, 59, 177], [1, 3, 74, 118], [1, 3, 115, 177], [1, 3, 118, 177], [1, 3, 168, 177], [1, 5, 15, 74], [1, 5, 15, 177], [1, 5, 25, 74], [1, 5, 59, 74], [1, 5, 59, 177], [1, 5, 74, 118], [1, 5, 74, 123], [1, 5, 74, 172], [1, 5, 118, 177], [1, 56, 59, 74], [1, 56, 59, 177], [1, 56, 168, 177], [1, 59, 74, 112], [1, 59, 74, 113], [1, 59, 74, 167], [1, 59, 112, 177], [1, 59, 113, 177], [1, 59, 167, 177], [1, 74, 112, 118], [1, 74, 113, 118], [1, 74, 113, 123], [1, 74, 113, 172], [1, 74, 167, 172], [1, 112, 115, 177], [1, 112, 118, 177], [1, 112, 168, 177], [1, 113, 118, 177]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen1 : (simpleSeedsPairHead 6 221 4 (4,225) 1).all (fun s => decide (s ∈ seeds1)) = true := by decide

private theorem budget1 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 1) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen1 s hs)
  simp only [seeds1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound2
  · exact bound4
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11
  · exact bound13
  · exact bound16
  · exact bound17
  · exact bound19
  · exact bound23
  · exact bound24
  · exact bound27
  · exact bound28
  · exact bound29
  · exact bound30
  · exact bound31
  · exact bound34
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
  · exact bound48
  · exact bound49
  · exact bound51
  · exact bound54
  · exact bound55
  · exact bound58

private def seeds2 : List (List ℕ) := [[1, 3, 9, 133], [1, 3, 15, 133], [1, 3, 15, 148], [1, 3, 115, 133], [1, 3, 118, 133], [1, 3, 118, 148], [1, 5, 15, 133], [1, 5, 15, 148], [1, 5, 25, 148], [1, 5, 118, 133], [1, 5, 118, 148], [1, 5, 123, 148], [1, 112, 115, 133], [1, 112, 118, 133], [1, 112, 118, 148], [1, 113, 118, 133], [1, 113, 118, 148], [1, 113, 123, 148]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen2 : (simpleSeedsPairHead 6 221 4 (4,225) 2).all (fun s => decide (s ∈ seeds2)) = true := by decide

private theorem budget2 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 2) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen2 s hs)
  simp only [seeds2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound1
  · exact bound6
  · exact bound7
  · exact bound12
  · exact bound14
  · exact bound15
  · exact bound21
  · exact bound22
  · exact bound26
  · exact bound32
  · exact bound33
  · exact bound35
  · exact bound50
  · exact bound52
  · exact bound53
  · exact bound56
  · exact bound57
  · exact bound59

private def seeds3 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen3 : (simpleSeedsPairHead 6 221 4 (4,225) 3).all (fun s => decide (s ∈ seeds3)) = true := by decide

private theorem budget3 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 3) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen3 s hs)
  simp only [seeds3,List.mem_cons,List.not_mem_nil,or_false] at h

private def seeds4 : List (List ℕ) := [[1, 3, 9, 45], [1, 3, 15, 45], [1, 3, 15, 75], [1, 5, 15, 45], [1, 5, 15, 75], [1, 5, 25, 75]]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen4 : (simpleSeedsPairHead 6 221 4 (4,225) 4).all (fun s => decide (s ∈ seeds4)) = true := by decide

private theorem budget4 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 4) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen4 s hs)
  simp only [seeds4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound0
  · exact bound3
  · exact bound5
  · exact bound18
  · exact bound20
  · exact bound25

private def seeds5 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen5 : (simpleSeedsPairHead 6 221 4 (4,225) 5).all (fun s => decide (s ∈ seeds5)) = true := by decide

private theorem budget5 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 5) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen5 s hs)
  simp only [seeds5,List.mem_cons,List.not_mem_nil,or_false] at h

private def seeds6 : List (List ℕ) := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem seen6 : (simpleSeedsPairHead 6 221 4 (4,225) 6).all (fun s => decide (s ∈ seeds6)) = true := by decide

private theorem budget6 (s : List ℕ) (hs : s ∈ simpleSeedsPairHead 6 221 4 (4,225) 6) :
    seedBudgetBag 6 221 bag s < 60 := by
  have h := of_decide_eq_true (List.all_eq_true.mp seen6 s hs)
  simp only [seeds6,List.mem_cons,List.not_mem_nil,or_false] at h

theorem bound_221_4_225 (s : List ℕ) (hs : s ∈ simpleSeedsPair 6 221 4 (4,225)) :
    seedBudgetBag 6 221 (ratioBag 6 221) s < 60 := by
  rw [ratio_eq]
  obtain ⟨h,hh,hs'⟩ := simple_seed_exists_head (4,225) hs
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
