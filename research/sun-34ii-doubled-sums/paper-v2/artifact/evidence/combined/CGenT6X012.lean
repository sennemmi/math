import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X012
private def w0 : List Nat := [0,36,72,108,24,5,42,78,114,60,186,84,120,96,192,126,147,198,148,204,35]
private theorem ok0 : checkList 6 [0,1,2] none ((hists 6 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [43,79,115,151,67,85,121,157,103,127,163,139,169,190,191]
private theorem ok1 : checkList 6 [0,1,2] none ((hists 6 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [86,122,158,194,128,164,200,170,206,212]
private theorem ok2 : checkList 6 [0,1,2] none ((hists 6 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [129,165,201,171,207,213]
private theorem ok3 : checkList 6 [0,1,2] none ((hists 6 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [172,208,214]
private theorem ok4 : checkList 6 [0,1,2] none ((hists 6 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [215]
private theorem ok5 : checkList 6 [0,1,2] none ((hists 6 2 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=3) (need : needed 6 none h=true) : Fits 6 [0,1,2] h := by
  apply table 6 [0,1,2] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2] none ok5 hd hneed
#print axioms positive
end T6X012
end Sun34.PaperC.Tables
