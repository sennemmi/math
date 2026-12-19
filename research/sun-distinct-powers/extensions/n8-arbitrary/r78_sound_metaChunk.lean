import r78_sound_scalar_core
import SevenEightTriangleRoot

namespace SunDistinctPowers.EightLocal.R78

/-- One independently checked short block of the multiplicity table. -/
def r78_tabBagChunk (t : Tab) (bag : List Nat) (lo len : Nat) : Bool :=
  (List.range' lo len).all fun r => at0 t.sc r == bag.count r

theorem r78_tabBagChunk_spec (t : Tab) (bag : List Nat) {lo len r : Nat}
    (h : r78_tabBagChunk t bag lo len = true) (hl : lo ≤ r) (hr : r < lo + len) :
    at0 t.sc r = bag.count r := by
  unfold r78_tabBagChunk at h
  have he := List.all_eq_true.mp h r (List.mem_range'.mpr ⟨r-lo,by omega,by omega⟩)
  exact beq_iff_eq.mp he

theorem r78_tabBagOK_of_values (t : Tab) (bag : List Nat)
    (hb : SeedChecker.ratioBag t.m t.d = bag)
    (h : ∀ r < t.d, at0 t.sc r = bag.count r) : r78_tabBagOK t = true := by
  unfold r78_tabBagOK
  change (List.range t.d).all (fun r => at0 t.sc r == (SeedChecker.ratioBag t.m t.d).count r) = true
  rw [hb]
  apply List.all_eq_true.mpr
  intro r hr
  exact beq_iff_eq.mpr (h r (List.mem_range.mp hr))

/-- `tabRange` already proves inverses for every coprime entry; no second long kernel scan. -/
theorem r78_ivOK_of_cells (t : Tab) (h : ∀ r < t.d, CellOK t r) : r78_ivOK t = true := by
  unfold r78_ivOK
  apply List.all_eq_true.mpr
  intro r hr
  apply decide_eq_true
  exact (h r (List.mem_range.mp hr)).1

end SunDistinctPowers.EightLocal.R78
