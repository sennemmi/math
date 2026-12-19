import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0134
private def w0 : List Nat := [0,512,1024,1536,256,40,3072,448,576,1088,1600,768,2568,3136,3648,1152,1664,1280,168,3200,3712,1728,1568,2584,3264,3776,288,2592,3328,3840,2600,3112,488,3120,496,4032,584,1096,1608,776,2632,904,3656,1160,1672,1288,2696,1416,3720,1736,792,2760,1928,3784,2081,2824,3168,3848,2664,3176,3688,3184,3976,505,1168,1680,1296,2704,3216,1488,1744,1304,2768,3280,2000,1312,2832,3344,1504,2728,3240,3024,3472,3760,3719,1752,1760,2776,3288,3800,2307,2840,3352,3864,363,1960,3032,3480,3992,4056,2308,2848,3360,3872,2856,3368,3040,3488,4000,4064,2605,3397,3048,3496,4008,4072,3504,4016,4080,4039]
private theorem ok0 : checkList 8 [0,1,3,4] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,2121,841,625,3657,1161,1673,2185,1353,3153,3721,1737,2249,1865,753,3785,2313,2153,3169,3849,873,3177,3913,3185,3697,3705,1169,1681,2193,1361,3217,1489,1745,2257,1873,3281,2001,2321,1377,3345,2513,2666,3409,3753,3249,3761,3769,1753,2265,1881,3289,3801,2329,1889,3353,3865,1897,3417,3929,3313,3825,4057,2337,2345,3361,3873,2892,3425,3937,948,2545,4065,2893,3433,3945,3441,3953,4073,3190,3982,4081,4089]
private theorem ok1 : checkList 8 [0,1,3,4] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,2706,1426,1210,1746,2258,2770,1938,3738,2322,2834,2450,1338,2898,2738,3754,1458,3762,3770,1754,2266,2778,1946,3802,2330,2842,2458,3866,2906,1962,3930,3251,3994,3834,2338,2850,2466,3874,2914,2474,3938,2482,4002,3898,2922,2930,3946,3477,4010,1533,3478,4018,4026,3775]
private theorem ok2 : checkList 8 [0,1,3,4] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,3291,2011,2331,2843,3355,2523,2907,3419,3035,3483,3323,2043,2339,2851,3363,2531,2915,3427,3043,3491,2547,3836,2923,3435,3051,3499,3059,3067,3507,3515,4062,4063]
private theorem ok3 : checkList 8 [0,1,3,4] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,3876,2916,3428,3940,3492,4004,4068,2924,3436,3948,3500,4012,4076,3508,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,3,4] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,3,4] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,3,4] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,3,4] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,3,4] h := by
  apply table 8 [0,1,3,4] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,4] none ok7 hd hneed
#print axioms positive
end T8X0134
end Sun34.PaperC.Tables
