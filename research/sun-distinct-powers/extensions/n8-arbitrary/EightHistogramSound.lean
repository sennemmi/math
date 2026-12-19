import EightSeedFrequency

namespace SunDistinctPowers.EightLocal.SeedChecker

def exteriorMax (ext : List ℕ) : ℕ :=
  (ext.eraseDups.map fun b => ext.count b).foldl Nat.max 0

def exteriorHeavy (ext : List ℕ) : Finset ℕ :=
  if exteriorMax ext = 0 then ∅ else
    (ext.eraseDups.filter fun b => ext.count b = exteriorMax ext).toFinset

private theorem init_le_foldMax (l : List ℕ) (a : ℕ) : a ≤ l.foldl Nat.max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih =>
    exact (Nat.le_max_left a b).trans (ih (Nat.max a b))

private theorem le_foldMax {l : List ℕ} {t : ℕ} (h : t ∈ l) (a : ℕ) :
    t ≤ l.foldl Nat.max a := by
  induction l generalizing a with
  | nil => simp at h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl|hh
    · exact (Nat.le_max_right a t).trans (init_le_foldMax l (Nat.max a t))
    · exact ih hh _

/-- A ratio image not in the heavy set contributes at most one less
than the maximal exterior count. Including an absent element is safe. -/
theorem exterior_count_le (ext : List ℕ) (b : ℕ) :
    ext.count b ≤ (exteriorMax ext - 1) + if b ∈ exteriorHeavy ext then 1 else 0 := by
  by_cases hb : b ∈ ext
  · have hle : ext.count b ≤ exteriorMax ext :=
      le_foldMax (l := ext.eraseDups.map fun y => ext.count y)
        (List.mem_map.mpr ⟨b,List.mem_eraseDups.mpr hb,rfl⟩) 0
    have hp : 0 < ext.count b := List.count_pos_iff.mpr hb
    have hM : exteriorMax ext ≠ 0 := by omega
    by_cases he : ext.count b = exteriorMax ext
    · have hm : b ∈ exteriorHeavy ext := by simp [exteriorHeavy,hM,hb,he]
      simp only [if_pos hm]
      omega
    · by_cases hm : b ∈ exteriorHeavy ext <;> simp only [hm,if_true,if_false] <;> omega
  · have hz : ext.count b = 0 := List.count_eq_zero.mpr hb
    simp [hz]

theorem exteriorHeavy_card_le (ext : List ℕ) :
    (exteriorHeavy ext).card ≤ if exteriorMax ext = 0 then 0 else
      ((ext.eraseDups.map fun b => ext.count b).filter
        fun n => n = exteriorMax ext).length := by
  unfold exteriorHeavy
  split
  · simp
  · rw [List.filter_map,List.length_map]
    exact List.toFinset_card_le _

#print axioms exterior_count_le
#print axioms exteriorHeavy_card_le
end SunDistinctPowers.EightLocal.SeedChecker