import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X04
private def w0 : List Nat := [0,8,16,24,0,40,48,56]
private theorem ok0 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [9,17,25,33,0,49,57]
private theorem ok1 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [18,26,34,42,0,58]
private theorem ok2 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [27,35,43,51,0]
private theorem ok3 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [36,44,52,60]
private theorem ok4 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [45,53,61]
private theorem ok5 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [54,62]
private theorem ok6 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [63]
private theorem ok7 : checkList 8 [0,4] (some [Slot.oppositePair]) ((hists 8 1 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=2) (need : needed 8 (some [Slot.oppositePair]) h=true) : Fits 8 [0,4] h := by
  apply table 8 [0,4] (some [Slot.oppositePair]) 1 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,4] (some [Slot.oppositePair]) ok7 hd hneed
#print axioms positive
end T8X04
end Sun34.PaperC.Tables
