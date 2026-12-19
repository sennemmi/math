import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X0134
private def w0 : List Nat := [0,216,72,0,864,180,252,78,654,900,1116,84,110,936,1152,666,882,183,888,204,1260,258,264,690,366,1122,85,726,912,1158,327,378,414,924,1230,211,506,732,948,1154,738,954,840,1020,176,617,0,975,846,1026,1242,1278,1032,1248,1284,1265]
private theorem ok0 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [259,475,331,0,1123,511,337,913,1159,343,369,1195,925,1141,1147,517,523,949,625,344,985,1171,586,637,1183,765,991,1207,997,1213,1279,0,1234,1285,1291]
private theorem ok1 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [518,734,590,0,770,596,1172,602,628,1184,776,782,1208,603,1244,845,1024,1250,1256,0]
private theorem ok2 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [777,993,849,1029,855,861,1035,1041,862,1283]
private theorem ok3 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [1036,1252,1288,1294]
private theorem ok4 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [1295]
private theorem ok5 : checkList 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 6 3 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=4) (need : needed 6 (some [Slot.oppositePair,Slot.oppositePair]) h=true) : Fits 6 [0,1,3,4] h := by
  apply table 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,3,4] (some [Slot.oppositePair,Slot.oppositePair]) ok5 hd hneed
#print axioms positive
end T6X0134
end Sun34.PaperC.Tables
