import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X014
private def w0 : List Nat := [0,36,12,3,144,180,42,48,114,25,186,74,120,156,182,126,162,198,168,204,185]
private theorem ok0 : checkList 6 [0,1,4] none ((hists 6 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [43,79,55,46,187,85,91,157,68,117,163,199,169,205,211]
private theorem ok1 : checkList 6 [0,1,4] none ((hists 6 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [86,122,98,89,128,134,200,160,206,212]
private theorem ok2 : checkList 6 [0,1,4] none ((hists 6 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [129,165,141,171,177,203]
private theorem ok3 : checkList 6 [0,1,4] none ((hists 6 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [172,208,214]
private theorem ok4 : checkList 6 [0,1,4] none ((hists 6 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [215]
private theorem ok5 : checkList 6 [0,1,4] none ((hists 6 2 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=3) (need : needed 6 none h=true) : Fits 6 [0,1,4] h := by
  apply table 6 [0,1,4] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,4] none ok5 hd hneed
#print axioms positive
end T6X014
end Sun34.PaperC.Tables
