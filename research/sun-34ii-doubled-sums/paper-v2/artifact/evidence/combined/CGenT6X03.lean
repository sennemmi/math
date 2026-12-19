import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X03
private def w0 : List Nat := [0,6,12,0,24,30]
private theorem ok0 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [7,13,19,0,31]
private theorem ok1 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [14,20,26,0]
private theorem ok2 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [21,27,33]
private theorem ok3 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [28,34]
private theorem ok4 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [35]
private theorem ok5 : checkList 6 [0,3] (some [Slot.oppositePair]) ((hists 6 1 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=2) (need : needed 6 (some [Slot.oppositePair]) h=true) : Fits 6 [0,3] h := by
  apply table 6 [0,3] (some [Slot.oppositePair]) 1 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,3] (some [Slot.oppositePair]) ok5 hd hneed
#print axioms positive
end T6X03
end Sun34.PaperC.Tables
