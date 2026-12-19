import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0124
private def w0 : List Nat := [0,512,1024,1536,256,320,48,3584,576,1088,1600,768,832,3136,456,1152,1664,272,1344,3200,3712,1728,1792,2584,3264,3776,288,2592,3328,3840,2600,3392,3904,390,3632,3591,584,1096,1608,776,2632,624,968,1160,1672,784,2696,1136,3720,1736,1800,2760,3160,3784,2081,2824,3168,3848,2888,3176,3912,3184,1008,4040,1168,1680,1184,2704,3216,1488,1744,1808,2768,3280,2000,2306,2832,3344,3744,2896,3408,3752,3248,3536,506,1752,1816,2776,3288,3800,1824,2840,3352,3864,2904,3416,3928,3312,3544,4056,2308,2848,3360,3872,2912,3424,3936,3376,3552,4064,2920,3432,3944,3461,3560,4072,3462,3568,4080,3647]
private theorem ok0 : checkList 8 [0,1,2,4] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,2121,841,905,633,1161,1673,2185,1353,1417,3721,1737,2249,857,1929,3785,2313,2377,3169,3849,873,3177,3913,3185,3977,975,1169,1681,2193,1361,3217,1209,1745,2257,1369,3281,1721,2321,2385,3345,3745,2666,3409,3753,3473,3761,3769,1753,2265,1769,3289,3801,2329,2393,3353,3865,2891,3417,3929,3481,3993,3833,2337,2401,3361,3873,2409,3425,3937,3489,4001,3897,2893,3433,3945,3497,4009,3961,3505,4017,4046,4047]
private theorem ok1 : checkList 8 [0,1,2,4] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,2706,1426,1490,1746,2258,2770,1938,2002,2322,2834,1442,2514,2898,2962,3754,1458,3762,3770,1754,2266,2778,1946,3802,2330,2842,1954,3866,2906,2970,3930,3251,3994,4058,2338,2850,2354,3874,2914,2978,3938,3476,4002,4066,2922,2986,3946,2994,4010,4074,3478,4018,4082,4090]
private theorem ok2 : checkList 8 [0,1,2,4] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,3291,2011,2331,2843,3355,2523,2907,3419,2027,3483,3547,2043,2339,2851,3363,2531,2915,3427,2539,3491,3555,3836,2923,3435,2939,3499,3563,4061,3507,3571,3579,4063]
private theorem ok3 : checkList 8 [0,1,2,4] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,3876,2916,3428,3940,3492,4004,4068,2924,3436,3948,3500,4012,4076,3508,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,2,4] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,2,4] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,2,4] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,2,4] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,2,4] h := by
  apply table 8 [0,1,2,4] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,4] none ok7 hd hneed
#print axioms positive
end T8X0124
end Sun34.PaperC.Tables
