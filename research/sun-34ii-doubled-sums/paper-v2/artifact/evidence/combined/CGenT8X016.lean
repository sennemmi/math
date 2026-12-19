import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X016
private def w0 : List Nat := [0,64,16,24,256,320,384,448,72,80,200,96,328,392,456,130,208,272,322,400,464,216,280,344,240,472,288,352,416,452,360,424,488,432,496,455]
private theorem ok0 : checkList 8 [0,1,6] none ((hists 8 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [73,137,89,97,329,393,457,145,153,273,169,401,465,203,281,345,395,473,289,353,417,313,361,425,489,433,497,505]
private theorem ok1 : checkList 8 [0,1,6] none ((hists 8 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [146,210,162,170,402,466,218,226,346,242,474,276,354,418,468,362,426,490,434,498,506]
private theorem ok2 : checkList 8 [0,1,6] none ((hists 8 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [219,283,235,243,475,291,299,419,315,349,427,491,435,499,507]
private theorem ok3 : checkList 8 [0,1,6] none ((hists 8 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [292,356,308,316,364,372,492,422,500,508]
private theorem ok4 : checkList 8 [0,1,6] none ((hists 8 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [365,429,381,437,445,495]
private theorem ok5 : checkList 8 [0,1,6] none ((hists 8 2 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [438,502,510]
private theorem ok6 : checkList 8 [0,1,6] none ((hists 8 2 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [511]
private theorem ok7 : checkList 8 [0,1,6] none ((hists 8 2 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=3) (need : needed 8 none h=true) : Fits 8 [0,1,6] h := by
  apply table 8 [0,1,6] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,6] none ok7 hd hneed
#print axioms positive
end T8X016
end Sun34.PaperC.Tables
