import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T6X01234
private def w0 : List Nat := [0,1296,432,108,24,5,1512,468,114,25,6696,444,110,5256,6912,3906,5292,1188,888,204,35,1548,474,115,5436,2412,445,3966,5652,2448,4002,5508,6804,924,6720,6701,2666,4332,5688,6984,4338,984,1200,5280,206,7632,4014,5310,1191,891,7362,7668,5332,7368,1284,215,1554,475,4146,2202,1698,2671,4362,2238,1704,4218,2214,6810,5460,6721,6882,3037,4398,2244,6990,4224,5520,1201,5281,7422,7098,765,5311,5022,6102,7458,2574,6108,5604,6900,6731,3098,4404,5700,6986,770,986,5052,6132,5808,644,4016,4052,5088,6168,5814,7110,6144,7440,7656,7637,4557,5943,5094,6174,7470,7686,1035,1251,1287,7758,5356,7372,7708,7764,1295]
private theorem ok0 : checkList 6 [0,1,2,3,4] none ((hists 6 4 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [1555,2851,1987,1663,1579,3067,2023,1669,1580,1999,1665,6811,5461,6847,2443,3103,2029,1670,6991,2000,5521,7207,5557,7063,2479,4221,5887,7243,5893,2539,6835,5569,6865,2446,6887,3109,2030,5701,3757,4226,5917,3793,5773,3769,7015,4592,5953,3799,5779,7075,6836,2320,6866,7657,7663,4653,5959,7255,2325,2541,7687,5571,5607,7723,7699,6112,7498,7729,2590,6911]
private theorem ok1 : checkList 6 [0,1,2,3,4] none ((hists 6 4 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [3110,4406,3542,3218,4622,3578,3224,3554,3220,7016,4658,3584,3225,3555,7076,7112,5776,7442,7448,7124,4664,3585,7256,5781,7472,7328,6147,7508,7334,3875,6208,7514,3880,7126,7667]
private theorem ok2 : checkList 6 [0,1,2,3,4] none ((hists 6 4 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [4665,5961,5097,6177,5133,5109,6213,5139,5110,7331,6219,5140,7336,7702,7763]
private theorem ok3 : checkList 6 [0,1,2,3,4] none ((hists 6 4 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [6220,7516,7732,7768,7774]
private theorem ok4 : checkList 6 [0,1,2,3,4] none ((hists 6 4 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [7775]
private theorem ok5 : checkList 6 [0,1,2,3,4] none ((hists 6 4 5).map (5 :: ·)) w5 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<6) (hn : h.length=5) (need : needed 6 none h=true) : Fits 6 [0,1,2,3,4] h := by
  apply table 6 [0,1,2,3,4] none 4 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 6 [0,1,2,3,4] none ok5 hd hneed
#print axioms positive
end T6X01234
end Sun34.PaperC.Tables
