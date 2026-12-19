import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X0123
private def w0 : List Nat := [0,216,432,108,24,5,252,468,324,240,1116,504,450,876,1152,126,882,1188,888,204,35,258,474,330,906,402,510,336,942,618,667,978,1134,924,1140,1121,516,722,948,1164,758,984,1200,960,1176,1272,759,990,1206,891,1227,1278,892,1228,1284,215]
private theorem ok0 : checkList 6 [0,1,2,3] none ((hists 6 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [259,475,691,367,283,511,727,583,499,763,709,1135,385,1141,1147,517,733,589,1165,769,595,1201,926,1237,1183,775,981,1207,1017,1243,1219,1018,1249,1150,1151]
private theorem ok1 : checkList 6 [0,1,2,3] none ((hists 6 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [518,734,950,626,770,986,842,1022,968,644,776,992,848,1028,854,1185,1034,1240,1276,1277]
private theorem ok2 : checkList 6 [0,1,2,3] none ((hists 6 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [777,993,1209,1029,1245,1281,1035,1251,1287,1293]
private theorem ok3 : checkList 6 [0,1,2,3] none ((hists 6 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [1036,1252,1288,1294]
private theorem ok4 : checkList 6 [0,1,2,3] none ((hists 6 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [1295]
private theorem ok5 : checkList 6 [0,1,2,3] none ((hists 6 3 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=4) (need : needed 6 none h=true) : Fits 6 [0,1,2,3] h := by
  apply table 6 [0,1,2,3] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3] none ok5 hd hneed
#print axioms positive
end T6X0123
end Sun34.PaperC.Tables
