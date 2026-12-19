import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X013
private def w0 : List Nat := [0,64,128,192,256,40,48,448,72,136,200,264,104,392,57,144,208,272,168,400,464,216,280,323,408,472,288,296,416,480,325,424,488,432,496,455]
private theorem ok0 : checkList 8 [0,1,3] none ((hists 8 2 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [73,137,201,265,329,113,121,145,209,273,337,177,465,217,281,345,241,473,289,353,396,481,361,369,489,398,497,505]
private theorem ok1 : checkList 8 [0,1,3] none ((hists 8 2 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [146,210,274,338,402,186,218,282,346,410,250,290,354,418,314,362,426,469,434,442,471]
private theorem ok2 : checkList 8 [0,1,3] none ((hists 8 2 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [219,283,347,411,475,291,355,419,483,363,427,491,435,499,507]
private theorem ok3 : checkList 8 [0,1,3] none ((hists 8 2 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [292,356,420,484,364,428,492,436,500,508]
private theorem ok4 : checkList 8 [0,1,3] none ((hists 8 2 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [365,429,493,437,501,509]
private theorem ok5 : checkList 8 [0,1,3] none ((hists 8 2 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [438,502,510]
private theorem ok6 : checkList 8 [0,1,3] none ((hists 8 2 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [511]
private theorem ok7 : checkList 8 [0,1,3] none ((hists 8 2 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=3) (need : needed 8 none h=true) : Fits 8 [0,1,3] h := by
  apply table 8 [0,1,3] none 2 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3] none ok7 hd hneed
#print axioms positive
end T8X013
end Sun34.PaperC.Tables
