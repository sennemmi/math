import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0135
private def w0 : List Nat := [0,512,1024,192,256,2560,48,3584,576,1088,200,768,2624,3136,960,1152,1216,272,2688,3200,3712,216,2072,2752,3264,3776,2080,2816,3328,3840,2600,424,3624,432,3520,4032,584,1096,1545,2120,329,3144,3593,1160,1224,2184,2640,3208,3720,1561,2248,2585,3272,3784,2312,2656,3336,3848,2664,3176,3625,3464,3976,3641,1168,1232,2192,2704,1424,3728,1240,2256,2768,3224,3792,2320,2832,1440,3856,2728,2960,3752,3248,3984,4048,1731,2264,2776,3288,3779,2328,2840,3352,2520,2883,2968,3907,3480,3544,4035,2336,2848,3360,3872,2856,2976,3880,3488,4000,4064,2885,2984,3909,3496,4008,4072,3504,4016,4080,4039]
private theorem ok0 : checkList 8 [0,1,3,5] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,777,841,3145,633,1161,1673,785,1353,3209,3721,1737,1801,857,3273,3785,801,2657,3337,3849,2665,3401,3913,3185,1009,1017,1169,1681,2130,2705,914,3729,1745,1809,2769,3225,3793,2146,2833,3170,3857,2897,3241,3921,3249,3761,4049,1753,1817,2777,3289,2009,1825,2841,3353,3809,2905,3417,2025,3313,3545,3833,2316,2849,3361,3873,2913,3425,3937,3468,3553,4065,2921,3433,3945,3441,3561,4073,3470,3569,4081,4089]
private theorem ok1 : checkList 8 [0,1,3,5] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,1362,1426,3730,1746,2258,1370,1938,3794,2322,2386,1442,3858,1386,3242,3922,3250,3986,3770,1754,2266,2715,3290,1499,2330,2394,3354,3810,2731,3418,3755,3482,3826,3834,2338,2402,3362,3874,2410,3426,3938,3490,4002,3898,2901,3434,3946,3498,4010,4053,3506,4018,4026,4055]
private theorem ok2 : checkList 8 [0,1,3,5] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,1947,2011,2331,2843,1955,2523,2907,2971,2027,1971,3827,3835,2339,2851,3300,3875,2915,2979,3939,3316,4003,4067,2923,2987,3947,2995,4011,4075,3486,4019,4083,4091]
private theorem ok3 : checkList 8 [0,1,3,5] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,2532,2916,3428,2540,3492,3556,2556,2924,3436,3885,3500,3564,3901,3508,3572,3580,4071]
private theorem ok4 : checkList 8 [0,1,3,5] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,3,5] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,3,5] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,3,5] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,3,5] h := by
  apply table 8 [0,1,3,5] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,5] none ok7 hd hneed
#print axioms positive
end T8X0135
end Sun34.PaperC.Tables
