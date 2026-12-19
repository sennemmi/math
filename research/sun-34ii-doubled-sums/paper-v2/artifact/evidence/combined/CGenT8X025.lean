import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X025
private def w0 : List Nat := [0,64,128,3,256,40,384,448,72,136,88,264,328,385,456,144,152,272,336,400,184,195,280,344,408,472,288,352,416,480,360,424,488,390,440,504]
private theorem ok0 : checkList 8 [0,2,5] none ((hists 8 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [73,137,201,76,329,113,457,145,209,161,337,401,458,217,225,345,409,473,268,353,417,481,361,425,489,433,497,463]
private theorem ok1 : checkList 8 [0,2,5] none ((hists 8 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [146,210,274,149,402,186,218,282,234,410,474,290,298,418,482,341,426,490,434,498,506]
private theorem ok2 : checkList 8 [0,2,5] none ((hists 8 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [219,283,347,222,475,291,355,307,483,363,371,491,414,499,507]
private theorem ok3 : checkList 8 [0,2,5] none ((hists 8 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [292,356,420,295,364,428,380,436,444,487]
private theorem ok4 : checkList 8 [0,2,5] none ((hists 8 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [365,429,493,437,501,509]
private theorem ok5 : checkList 8 [0,2,5] none ((hists 8 2 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [438,502,510]
private theorem ok6 : checkList 8 [0,2,5] none ((hists 8 2 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [511]
private theorem ok7 : checkList 8 [0,2,5] none ((hists 8 2 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=3) (need : needed 8 none h=true) : Fits 8 [0,2,5] h := by
  apply table 8 [0,2,5] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,5] none ok7 hd hneed
#print axioms positive
end T8X025
end Sun34.PaperC.Tables
