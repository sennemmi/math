import r78_sound_table

namespace SunDistinctPowers.EightLocal.R78

/-- Compute the positive ratios from the already checked bag instead of
renormalizing a potentially large array projection for every residue. -/
def r78_posFromBag (d : Nat) (L : List Nat) : List Nat :=
  (List.range d).filter (fun r => 0 < L.count r)

theorem r78_posFromBag_eq (t : Tab) (h : r78_tabBagOK t = true) :
    pos t = r78_posFromBag t.d (SeedChecker.ratioBag t.m t.d) := by
  unfold pos r78_posFromBag
  apply List.filter_congr
  intro r hr
  rw [r78_tabBag_spec t h (List.mem_range.mp hr)]

end SunDistinctPowers.EightLocal.R78
