import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X0124
private def w0 : List Nat := [0,216,12,108,24,1080,252,288,114,900,186,0,660,936,1152,666,972,1188,0,1104,1085,258,294,690,151,402,300,726,157,1158,762,918,1194,924,1105,1266,506,732,948,1154,768,984,1190,960,1056,212,774,990,1206,1011,1062,1278,1012,1068,1284,1115]
private theorem ok0 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [259,475,271,367,283,511,547,373,1159,0,919,1195,925,1231,0,517,553,949,410,559,985,416,1021,1177,1183,765,991,1207,1027,1243,1219,1033,1249,1270,1271]
private theorem ok1 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [518,734,530,626,770,806,632,0,1178,1184,776,812,1208,818,1244,1280,1024,1250,1286,1292]
private theorem ok2 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [777,993,789,1029,1065,0,1035,1071,1077,1283]
private theorem ok3 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [1036,1252,1288,1294]
private theorem ok4 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [1295]
private theorem ok5 : checkList 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ((hists 6 3 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=4) (need : needed 6 (some [Slot.trit,Slot.single]) h=true) : Fits 6 [0,1,2,4] h := by
  apply table 6 [0,1,2,4] (some [Slot.trit,Slot.single]) 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,4] (some [Slot.trit,Slot.single]) ok5 hd hneed
#print axioms positive
end T6X0124
end Sun34.PaperC.Tables
