import EightModularScore

namespace SunDistinctPowers.EightLocal.SevenEightChains

abbrev Weights := Fin 8 → Fin 8
def wt (w : Weights) (i : Fin 8) : ℕ := (w i).val+1
def gapOK (x y : ℕ) : Prop :=
  let n := max x y - min x y
  0 < n / Nat.gcd n (210^12) ∧ n / Nat.gcd n (210^12) ≤ 64
instance (x y : ℕ) : Decidable (gapOK x y) := by
  unfold gapOK
  infer_instance
def orderedDistinct (w : Weights) : Prop :=
  ∀ i j : Fin 8, i < j → w i ≠ w j
instance (w : Weights) : Decidable (orderedDistinct w) := by
  unfold orderedDistinct
  infer_instance
def cp (a u v : ℕ) (i : Fin 8) : ℕ :=
  if i.val < a then u*2^i.val else v*2^(i.val-a)
def insideOK (a : ℕ) (w : Weights) : Prop :=
  orderedDistinct w ∧
  ∀ i j : Fin 8, i < j → (i.val < a ↔ j.val < a) →
    gapOK (wt w i * cp a 1 1 i) (wt w j * cp a 1 1 j)
instance (a : ℕ) (w : Weights) : Decidable (insideOK a w) := by
  unfold insideOK
  infer_instance
def allOK (v : Fin 8 → ℕ) (w : Weights) : Prop :=
  orderedDistinct w ∧ ∀ i j : Fin 8, i < j → gapOK (wt w i * v i) (wt w j * v j)
instance (v : Fin 8 → ℕ) (w : Weights) : Decidable (allOK v w) := by
  unfold allOK
  infer_instance
def oneW : Weights := ![1,3,2,4,5,6,7,0]
theorem oneW_OK : insideOK 8 oneW := by decide +kernel
def base1 : Weights := ![0,1,3,2,4,5,6,7]
theorem baseOK1 : insideOK 1 base1 := by decide +kernel
def reply_1_0_1 : Weights := ![0,2,3,6,7,4,5,1]
theorem good_1_0_1 : allOK (cp 1 (wt base1 1 * 2^(1-1)) (wt base1 0 * 2^0)) reply_1_0_1 := by decide +kernel
def reply_1_0_2 : Weights := ![0,1,4,5,7,6,3,2]
theorem good_1_0_2 : allOK (cp 1 (wt base1 2 * 2^(2-1)) (wt base1 0 * 2^0)) reply_1_0_2 := by decide +kernel
def reply_1_0_3 : Weights := ![0,1,3,4,2,5,6,7]
theorem good_1_0_3 : allOK (cp 1 (wt base1 3 * 2^(3-1)) (wt base1 0 * 2^0)) reply_1_0_3 := by decide +kernel
def reply_1_0_4 : Weights := ![0,1,3,2,5,4,6,7]
theorem good_1_0_4 : allOK (cp 1 (wt base1 4 * 2^(4-1)) (wt base1 0 * 2^0)) reply_1_0_4 := by decide +kernel
def reply_1_0_5 : Weights := ![0,1,3,2,4,6,5,7]
theorem good_1_0_5 : allOK (cp 1 (wt base1 5 * 2^(5-1)) (wt base1 0 * 2^0)) reply_1_0_5 := by decide +kernel
def reply_1_0_6 : Weights := ![0,1,3,2,4,6,5,7]
theorem good_1_0_6 : allOK (cp 1 (wt base1 6 * 2^(6-1)) (wt base1 0 * 2^0)) reply_1_0_6 := by decide +kernel
def reply_1_0_7 : Weights := ![0,1,3,2,5,7,6,4]
theorem good_1_0_7 : allOK (cp 1 (wt base1 7 * 2^(7-1)) (wt base1 0 * 2^0)) reply_1_0_7 := by decide +kernel

theorem replies1 (i j : Fin 8) (hi : i.val < 1) (hj : 1 ≤ j.val) :
    ∃ w : Weights, allOK (cp 1 (wt base1 j * 2^(j.val-1)) (wt base1 i * 2^i.val)) w := by
  have hi' : i = 0 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases i <;> simp_all
  have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases j <;> simp_all
  rcases hi' with rfl <;>
    rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨reply_1_0_1,good_1_0_1⟩
  · exact ⟨reply_1_0_2,good_1_0_2⟩
  · exact ⟨reply_1_0_3,good_1_0_3⟩
  · exact ⟨reply_1_0_4,good_1_0_4⟩
  · exact ⟨reply_1_0_5,good_1_0_5⟩
  · exact ⟨reply_1_0_6,good_1_0_6⟩
  · exact ⟨reply_1_0_7,good_1_0_7⟩
def base2 : Weights := ![0,1,2,3,4,6,7,5]
theorem baseOK2 : insideOK 2 base2 := by decide +kernel
def reply_2_0_2 : Weights := ![0,1,3,2,4,6,7,5]
theorem good_2_0_2 : allOK (cp 2 (wt base2 2 * 2^(2-2)) (wt base2 0 * 2^0)) reply_2_0_2 := by decide +kernel
def reply_2_0_3 : Weights := ![0,1,2,4,3,6,7,5]
theorem good_2_0_3 : allOK (cp 2 (wt base2 3 * 2^(3-2)) (wt base2 0 * 2^0)) reply_2_0_3 := by decide +kernel
def reply_2_0_4 : Weights := ![0,1,2,3,6,4,7,5]
theorem good_2_0_4 : allOK (cp 2 (wt base2 4 * 2^(4-2)) (wt base2 0 * 2^0)) reply_2_0_4 := by decide +kernel
def reply_2_0_5 : Weights := ![0,1,3,5,4,2,6,7]
theorem good_2_0_5 : allOK (cp 2 (wt base2 5 * 2^(5-2)) (wt base2 0 * 2^0)) reply_2_0_5 := by decide +kernel
def reply_2_0_6 : Weights := ![0,1,7,5,3,2,4,6]
theorem good_2_0_6 : allOK (cp 2 (wt base2 6 * 2^(6-2)) (wt base2 0 * 2^0)) reply_2_0_6 := by decide +kernel
def reply_2_0_7 : Weights := ![0,1,2,5,6,7,4,3]
theorem good_2_0_7 : allOK (cp 2 (wt base2 7 * 2^(7-2)) (wt base2 0 * 2^0)) reply_2_0_7 := by decide +kernel
def reply_2_1_2 : Weights := ![0,1,6,7,4,3,2,5]
theorem good_2_1_2 : allOK (cp 2 (wt base2 2 * 2^(2-2)) (wt base2 1 * 2^1)) reply_2_1_2 := by decide +kernel
def reply_2_1_3 : Weights := ![0,1,2,4,3,6,7,5]
theorem good_2_1_3 : allOK (cp 2 (wt base2 3 * 2^(3-2)) (wt base2 1 * 2^1)) reply_2_1_3 := by decide +kernel
def reply_2_1_4 : Weights := ![0,1,2,4,6,7,5,3]
theorem good_2_1_4 : allOK (cp 2 (wt base2 4 * 2^(4-2)) (wt base2 1 * 2^1)) reply_2_1_4 := by decide +kernel
def reply_2_1_5 : Weights := ![0,1,2,4,6,7,5,3]
theorem good_2_1_5 : allOK (cp 2 (wt base2 5 * 2^(5-2)) (wt base2 1 * 2^1)) reply_2_1_5 := by decide +kernel
def reply_2_1_6 : Weights := ![0,1,2,3,6,7,4,5]
theorem good_2_1_6 : allOK (cp 2 (wt base2 6 * 2^(6-2)) (wt base2 1 * 2^1)) reply_2_1_6 := by decide +kernel
def reply_2_1_7 : Weights := ![0,1,2,4,6,7,5,3]
theorem good_2_1_7 : allOK (cp 2 (wt base2 7 * 2^(7-2)) (wt base2 1 * 2^1)) reply_2_1_7 := by decide +kernel

theorem replies2 (i j : Fin 8) (hi : i.val < 2) (hj : 2 ≤ j.val) :
    ∃ w : Weights, allOK (cp 2 (wt base2 j * 2^(j.val-2)) (wt base2 i * 2^i.val)) w := by
  have hi' : i = 0 ∨ i = 1 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases i <;> simp_all
  have hj' : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases j <;> simp_all
  rcases hi' with rfl|rfl <;>
    rcases hj' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨reply_2_0_2,good_2_0_2⟩
  · exact ⟨reply_2_0_3,good_2_0_3⟩
  · exact ⟨reply_2_0_4,good_2_0_4⟩
  · exact ⟨reply_2_0_5,good_2_0_5⟩
  · exact ⟨reply_2_0_6,good_2_0_6⟩
  · exact ⟨reply_2_0_7,good_2_0_7⟩
  · exact ⟨reply_2_1_2,good_2_1_2⟩
  · exact ⟨reply_2_1_3,good_2_1_3⟩
  · exact ⟨reply_2_1_4,good_2_1_4⟩
  · exact ⟨reply_2_1_5,good_2_1_5⟩
  · exact ⟨reply_2_1_6,good_2_1_6⟩
  · exact ⟨reply_2_1_7,good_2_1_7⟩
def base3 : Weights := ![0,1,2,3,4,5,6,7]
theorem baseOK3 : insideOK 3 base3 := by decide +kernel
def reply_3_0_3 : Weights := ![0,1,2,4,3,5,6,7]
theorem good_3_0_3 : allOK (cp 3 (wt base3 3 * 2^(3-3)) (wt base3 0 * 2^0)) reply_3_0_3 := by decide +kernel
def reply_3_0_4 : Weights := ![0,1,2,3,5,4,6,7]
theorem good_3_0_4 : allOK (cp 3 (wt base3 4 * 2^(4-3)) (wt base3 0 * 2^0)) reply_3_0_4 := by decide +kernel
def reply_3_0_5 : Weights := ![0,1,2,5,3,6,4,7]
theorem good_3_0_5 : allOK (cp 3 (wt base3 5 * 2^(5-3)) (wt base3 0 * 2^0)) reply_3_0_5 := by decide +kernel
def reply_3_0_6 : Weights := ![0,2,1,6,7,5,4,3]
theorem good_3_0_6 : allOK (cp 3 (wt base3 6 * 2^(6-3)) (wt base3 0 * 2^0)) reply_3_0_6 := by decide +kernel
def reply_3_0_7 : Weights := ![1,2,0,7,5,3,4,6]
theorem good_3_0_7 : allOK (cp 3 (wt base3 7 * 2^(7-3)) (wt base3 0 * 2^0)) reply_3_0_7 := by decide +kernel
def reply_3_1_3 : Weights := ![0,1,2,4,3,6,7,5]
theorem good_3_1_3 : allOK (cp 3 (wt base3 3 * 2^(3-3)) (wt base3 1 * 2^1)) reply_3_1_3 := by decide +kernel
def reply_3_1_4 : Weights := ![0,1,2,3,5,6,7,4]
theorem good_3_1_4 : allOK (cp 3 (wt base3 4 * 2^(4-3)) (wt base3 1 * 2^1)) reply_3_1_4 := by decide +kernel
def reply_3_1_5 : Weights := ![0,1,2,3,4,6,5,7]
theorem good_3_1_5 : allOK (cp 3 (wt base3 5 * 2^(5-3)) (wt base3 1 * 2^1)) reply_3_1_5 := by decide +kernel
def reply_3_1_6 : Weights := ![0,1,2,3,5,4,7,6]
theorem good_3_1_6 : allOK (cp 3 (wt base3 6 * 2^(6-3)) (wt base3 1 * 2^1)) reply_3_1_6 := by decide +kernel
def reply_3_1_7 : Weights := ![0,1,2,3,5,4,7,6]
theorem good_3_1_7 : allOK (cp 3 (wt base3 7 * 2^(7-3)) (wt base3 1 * 2^1)) reply_3_1_7 := by decide +kernel
def reply_3_2_3 : Weights := ![0,2,1,3,6,7,4,5]
theorem good_3_2_3 : allOK (cp 3 (wt base3 3 * 2^(3-3)) (wt base3 2 * 2^2)) reply_3_2_3 := by decide +kernel
def reply_3_2_4 : Weights := ![1,2,3,5,6,7,0,4]
theorem good_3_2_4 : allOK (cp 3 (wt base3 4 * 2^(4-3)) (wt base3 2 * 2^2)) reply_3_2_4 := by decide +kernel
def reply_3_2_5 : Weights := ![0,1,2,3,4,6,5,7]
theorem good_3_2_5 : allOK (cp 3 (wt base3 5 * 2^(5-3)) (wt base3 2 * 2^2)) reply_3_2_5 := by decide +kernel
def reply_3_2_6 : Weights := ![0,1,2,3,4,6,5,7]
theorem good_3_2_6 : allOK (cp 3 (wt base3 6 * 2^(6-3)) (wt base3 2 * 2^2)) reply_3_2_6 := by decide +kernel
def reply_3_2_7 : Weights := ![0,1,2,3,4,5,7,6]
theorem good_3_2_7 : allOK (cp 3 (wt base3 7 * 2^(7-3)) (wt base3 2 * 2^2)) reply_3_2_7 := by decide +kernel

theorem replies3 (i j : Fin 8) (hi : i.val < 3) (hj : 3 ≤ j.val) :
    ∃ w : Weights, allOK (cp 3 (wt base3 j * 2^(j.val-3)) (wt base3 i * 2^i.val)) w := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases i <;> simp_all
  have hj' : j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases j <;> simp_all
  rcases hi' with rfl|rfl|rfl <;>
    rcases hj' with rfl|rfl|rfl|rfl|rfl
  · exact ⟨reply_3_0_3,good_3_0_3⟩
  · exact ⟨reply_3_0_4,good_3_0_4⟩
  · exact ⟨reply_3_0_5,good_3_0_5⟩
  · exact ⟨reply_3_0_6,good_3_0_6⟩
  · exact ⟨reply_3_0_7,good_3_0_7⟩
  · exact ⟨reply_3_1_3,good_3_1_3⟩
  · exact ⟨reply_3_1_4,good_3_1_4⟩
  · exact ⟨reply_3_1_5,good_3_1_5⟩
  · exact ⟨reply_3_1_6,good_3_1_6⟩
  · exact ⟨reply_3_1_7,good_3_1_7⟩
  · exact ⟨reply_3_2_3,good_3_2_3⟩
  · exact ⟨reply_3_2_4,good_3_2_4⟩
  · exact ⟨reply_3_2_5,good_3_2_5⟩
  · exact ⟨reply_3_2_6,good_3_2_6⟩
  · exact ⟨reply_3_2_7,good_3_2_7⟩
def base4 : Weights := ![0,1,2,3,4,5,6,7]
theorem baseOK4 : insideOK 4 base4 := by decide +kernel
def reply_4_0_4 : Weights := ![0,1,2,3,5,4,6,7]
theorem good_4_0_4 : allOK (cp 4 (wt base4 4 * 2^(4-4)) (wt base4 0 * 2^0)) reply_4_0_4 := by decide +kernel
def reply_4_0_5 : Weights := ![0,1,2,3,5,6,4,7]
theorem good_4_0_5 : allOK (cp 4 (wt base4 5 * 2^(5-4)) (wt base4 0 * 2^0)) reply_4_0_5 := by decide +kernel
def reply_4_0_6 : Weights := ![0,2,4,1,7,6,3,5]
theorem good_4_0_6 : allOK (cp 4 (wt base4 6 * 2^(6-4)) (wt base4 0 * 2^0)) reply_4_0_6 := by decide +kernel
def reply_4_0_7 : Weights := ![6,2,0,1,3,7,5,4]
theorem good_4_0_7 : allOK (cp 4 (wt base4 7 * 2^(7-4)) (wt base4 0 * 2^0)) reply_4_0_7 := by decide +kernel
def reply_4_1_4 : Weights := ![0,1,2,4,6,7,5,3]
theorem good_4_1_4 : allOK (cp 4 (wt base4 4 * 2^(4-4)) (wt base4 1 * 2^1)) reply_4_1_4 := by decide +kernel
def reply_4_1_5 : Weights := ![0,1,2,3,4,6,5,7]
theorem good_4_1_5 : allOK (cp 4 (wt base4 5 * 2^(5-4)) (wt base4 1 * 2^1)) reply_4_1_5 := by decide +kernel
def reply_4_1_6 : Weights := ![0,1,2,3,7,5,4,6]
theorem good_4_1_6 : allOK (cp 4 (wt base4 6 * 2^(6-4)) (wt base4 1 * 2^1)) reply_4_1_6 := by decide +kernel
def reply_4_1_7 : Weights := ![0,1,2,3,7,5,4,6]
theorem good_4_1_7 : allOK (cp 4 (wt base4 7 * 2^(7-4)) (wt base4 1 * 2^1)) reply_4_1_7 := by decide +kernel
def reply_4_2_4 : Weights := ![1,2,3,5,6,7,0,4]
theorem good_4_2_4 : allOK (cp 4 (wt base4 4 * 2^(4-4)) (wt base4 2 * 2^2)) reply_4_2_4 := by decide +kernel
def reply_4_2_5 : Weights := ![0,1,2,3,4,6,5,7]
theorem good_4_2_5 : allOK (cp 4 (wt base4 5 * 2^(5-4)) (wt base4 2 * 2^2)) reply_4_2_5 := by decide +kernel
def reply_4_2_6 : Weights := ![0,1,2,3,6,5,4,7]
theorem good_4_2_6 : allOK (cp 4 (wt base4 6 * 2^(6-4)) (wt base4 2 * 2^2)) reply_4_2_6 := by decide +kernel
def reply_4_2_7 : Weights := ![0,1,2,3,7,6,5,4]
theorem good_4_2_7 : allOK (cp 4 (wt base4 7 * 2^(7-4)) (wt base4 2 * 2^2)) reply_4_2_7 := by decide +kernel
def reply_4_3_4 : Weights := ![1,5,6,7,3,2,4,0]
theorem good_4_3_4 : allOK (cp 4 (wt base4 4 * 2^(4-4)) (wt base4 3 * 2^3)) reply_4_3_4 := by decide +kernel
def reply_4_3_5 : Weights := ![0,1,4,6,7,5,3,2]
theorem good_4_3_5 : allOK (cp 4 (wt base4 5 * 2^(5-4)) (wt base4 3 * 2^3)) reply_4_3_5 := by decide +kernel
def reply_4_3_6 : Weights := ![0,1,3,4,7,2,5,6]
theorem good_4_3_6 : allOK (cp 4 (wt base4 6 * 2^(6-4)) (wt base4 3 * 2^3)) reply_4_3_6 := by decide +kernel
def reply_4_3_7 : Weights := ![0,1,2,3,4,5,7,6]
theorem good_4_3_7 : allOK (cp 4 (wt base4 7 * 2^(7-4)) (wt base4 3 * 2^3)) reply_4_3_7 := by decide +kernel

theorem replies4 (i j : Fin 8) (hi : i.val < 4) (hj : 4 ≤ j.val) :
    ∃ w : Weights, allOK (cp 4 (wt base4 j * 2^(j.val-4)) (wt base4 i * 2^i.val)) w := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases i <;> simp_all
  have hj' : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    apply Decidable.byContradiction
    intro h
    push_neg at h
    fin_cases j <;> simp_all
  rcases hi' with rfl|rfl|rfl|rfl <;>
    rcases hj' with rfl|rfl|rfl|rfl
  · exact ⟨reply_4_0_4,good_4_0_4⟩
  · exact ⟨reply_4_0_5,good_4_0_5⟩
  · exact ⟨reply_4_0_6,good_4_0_6⟩
  · exact ⟨reply_4_0_7,good_4_0_7⟩
  · exact ⟨reply_4_1_4,good_4_1_4⟩
  · exact ⟨reply_4_1_5,good_4_1_5⟩
  · exact ⟨reply_4_1_6,good_4_1_6⟩
  · exact ⟨reply_4_1_7,good_4_1_7⟩
  · exact ⟨reply_4_2_4,good_4_2_4⟩
  · exact ⟨reply_4_2_5,good_4_2_5⟩
  · exact ⟨reply_4_2_6,good_4_2_6⟩
  · exact ⟨reply_4_2_7,good_4_2_7⟩
  · exact ⟨reply_4_3_4,good_4_3_4⟩
  · exact ⟨reply_4_3_5,good_4_3_5⟩
  · exact ⟨reply_4_3_6,good_4_3_6⟩
  · exact ⟨reply_4_3_7,good_4_3_7⟩

theorem doubleTable {a : ℕ} (ha : 1 ≤ a ∧ a ≤ 4) :
    ∃ w : Weights, insideOK a w ∧
      ∀ i j : Fin 8, i.val < a → a ≤ j.val →
        ∃ v : Weights, allOK (cp a (wt w j * 2^(j.val-a)) (wt w i * 2^i.val)) v := by
  obtain ⟨hl,hu⟩ := ha
  interval_cases a
  · exact ⟨base1,baseOK1,replies1⟩
  · exact ⟨base2,baseOK2,replies2⟩
  · exact ⟨base3,baseOK3,replies3⟩
  · exact ⟨base4,baseOK4,replies4⟩

#print axioms oneW_OK
#print axioms doubleTable
end SunDistinctPowers.EightLocal.SevenEightChains
