import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X014
private def w0 : List Nat := [0,64,128,192,32,40,384,448,72,136,200,33,328,112,456,144,208,160,336,400,450,216,224,344,408,472,260,352,416,480,360,424,488,432,496,455]
private theorem ok0 : checkList 8 [0,1,4] none ((hists 8 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [73,137,201,265,105,113,457,145,209,273,106,401,185,217,281,233,409,473,289,297,417,481,333,425,489,433,497,505]
private theorem ok1 : checkList 8 [0,1,4] none ((hists 8 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [146,210,274,338,178,186,218,282,346,179,474,290,354,306,482,362,370,490,406,498,506]
private theorem ok2 : checkList 8 [0,1,4] none ((hists 8 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [219,283,347,411,251,291,355,419,252,363,427,379,435,443,479]
private theorem ok3 : checkList 8 [0,1,4] none ((hists 8 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [292,356,420,484,364,428,492,436,500,508]
private theorem ok4 : checkList 8 [0,1,4] none ((hists 8 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [365,429,493,437,501,509]
private theorem ok5 : checkList 8 [0,1,4] none ((hists 8 2 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [438,502,510]
private theorem ok6 : checkList 8 [0,1,4] none ((hists 8 2 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [511]
private theorem ok7 : checkList 8 [0,1,4] none ((hists 8 2 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=3) (need : needed 8 none h=true) : Fits 8 [0,1,4] h := by
  apply table 8 [0,1,4] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4] none ok7 hd hneed
#print axioms positive
end T8X014
end Sun34.PaperC.Tables
