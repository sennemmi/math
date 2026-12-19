import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0145
private def w0 : List Nat := [0,512,1024,192,0,2560,3072,448,576,1088,704,2056,2624,3136,3648,1152,208,2064,2688,3200,3712,216,259,2752,3264,3776,2080,2592,3104,452,2600,3112,3008,3456,3968,4032,584,1096,712,2120,840,3144,3656,1160,720,2184,1352,3208,3720,728,2248,2648,3272,3784,772,864,928,2504,2664,3400,3912,3184,3696,4040,1168,1176,2192,2704,1424,3728,1730,2256,2768,3224,3792,2208,2720,2448,3744,2896,1448,3920,3248,3984,4034,1731,2264,2776,3288,3779,2272,2784,2456,2520,2904,3416,3032,3480,3971,1991,0,2820,2464,2528,2912,3424,3936,3488,4000,4064,2920,3432,3944,3496,4008,4072,3504,4016,4080,4039]
private theorem ok0 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,777,0,3145,3657,1161,1673,1289,2641,3209,3721,1737,793,2649,3273,3785,801,844,3337,3849,2665,3177,3689,3185,3697,4041,1169,1681,1297,2705,1425,3729,1745,1305,2769,1937,3793,1313,2833,3233,3857,1357,1449,1513,3249,3985,3769,1753,1761,2777,3289,2009,2315,2841,3353,3809,2793,3305,3033,3481,2033,3833,2316,2849,3361,3873,2857,3369,3041,3489,4001,4065,0,3405,3049,3497,4009,4073,3505,4017,4081,4089]
private theorem ok1 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,1362,0,3730,1746,2258,1874,3226,3794,2322,1378,3234,3858,1386,1429,3922,3250,3762,3770,1754,2266,1882,3290,2010,2330,1890,3354,2522,1898,3418,3818,1942,2034,3834,2338,2346,3362,3874,2900,3426,3938,3378,3890,4066,2901,3434,3946,3442,3954,4074,0,3990,4082,4090]
private theorem ok2 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,1947,0,2331,2843,2459,3811,2907,1963,3819,1971,2014,3835,2339,2851,2467,3875,2915,2475,3939,2483,4003,2527,2923,2931,3947,3485,4011,3963,3486,4019,4027,0]
private theorem ok3 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,2532,2916,3428,3044,3492,2548,2556,2924,3436,3052,3500,3060,3068,3508,3516,4070,4071]
private theorem ok4 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 (some [Slot.oppositePair,Slot.oppositePair]) h=true) : Fits 8 [0,1,4,5] h := by
  apply table 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,5] (some [Slot.oppositePair,Slot.oppositePair]) ok7 hd hneed
#print axioms positive
end T8X0145
end Sun34.PaperC.Tables
