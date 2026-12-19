import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0125
private def w0 : List Nat := [0,512,1024,24,256,320,3072,3584,576,1088,704,264,2624,560,3648,1152,1216,1280,2688,3200,3600,1539,2072,2752,3264,3776,2080,2816,3328,3840,2880,3392,3904,3120,3632,3591,584,1096,712,2120,840,624,3656,1160,1224,2184,848,3208,1480,728,2248,2648,3272,3784,2312,2376,3336,3848,2664,3400,3912,3121,3528,4040,1168,1232,2192,2704,3202,1488,1240,2256,2768,3266,3792,2320,2832,3232,3856,2896,3240,3920,3248,3970,4048,1731,2264,2776,3288,3779,2328,2840,3352,3843,2904,3416,3032,3312,3544,3643,2336,2848,3360,3872,2912,3424,3936,3376,3552,4064,2920,3432,3944,3461,3560,4072,3462,3568,4080,3647]
private theorem ok0 : checkList 8 [0,1,2,5] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,609,841,905,3657,1161,1673,1289,849,3209,1145,1737,1801,1865,3273,3785,2124,2657,3337,3849,2665,3401,3913,3465,3977,3705,1169,1681,1297,2705,1425,1209,1745,1809,2769,1433,3793,1313,2833,3233,3857,2897,2961,3921,3249,3985,3706,1753,1817,2777,3289,3787,1825,2841,3353,3851,2905,3417,3817,3481,3825,3833,2316,2849,3361,3873,2913,3425,3937,3489,4001,3897,2921,3433,3945,3497,4009,3961,3505,4017,4046,4047]
private theorem ok1 : checkList 8 [0,1,2,5] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,1194,1426,1490,1746,2258,1874,1434,3794,2322,2386,2450,3858,2709,3242,3922,3250,3986,4050,1754,2266,1882,3290,2010,2330,2394,3354,2018,1898,3418,3818,3482,3546,3834,2338,2402,3362,3874,2410,3426,3938,3490,4002,4066,2901,3434,3946,3498,4010,4074,3506,4018,4082,4090]
private theorem ok2 : checkList 8 [0,1,2,5] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,1779,2011,2331,2843,2459,2019,2907,2971,3035,3294,3827,3835,2339,2851,2467,3875,2915,2979,3939,2483,4003,4067,2923,2987,3947,2995,4011,4075,3486,4019,4083,4091]
private theorem ok3 : checkList 8 [0,1,2,5] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,2364,2916,3428,3044,3492,3556,3879,2924,3436,3052,3500,3564,3068,3508,3572,3580,4071]
private theorem ok4 : checkList 8 [0,1,2,5] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,2,5] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,2,5] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,2,5] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,2,5] h := by
  apply table 8 [0,1,2,5] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,5] none ok7 hd hneed
#print axioms positive
end T8X0125
end Sun34.PaperC.Tables
