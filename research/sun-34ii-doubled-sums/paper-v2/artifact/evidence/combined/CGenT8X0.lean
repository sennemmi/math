import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0
private def w0 : List Nat := [0]
private theorem ok0 : checkList 8 [0] none ((hists 8 0 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [1]
private theorem ok1 : checkList 8 [0] none ((hists 8 0 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [2]
private theorem ok2 : checkList 8 [0] none ((hists 8 0 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [3]
private theorem ok3 : checkList 8 [0] none ((hists 8 0 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [4]
private theorem ok4 : checkList 8 [0] none ((hists 8 0 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [5]
private theorem ok5 : checkList 8 [0] none ((hists 8 0 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [6]
private theorem ok6 : checkList 8 [0] none ((hists 8 0 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [7]
private theorem ok7 : checkList 8 [0] none ((hists 8 0 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=1) (need : needed 8 none h=true) : Fits 8 [0] h := by
  apply table 8 [0] none 0 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0] none ok7 hd hneed
#print axioms positive
end T8X0
end Sun34.PaperC.Tables
