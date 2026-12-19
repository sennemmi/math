import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0126
private def w0 : List Nat := [0,512,128,192,32,2560,3072,3584,576,640,704,2112,328,3136,3648,144,1552,2176,2688,3088,3712,1560,2240,2752,3264,3608,2304,2816,3328,3840,2880,3392,3904,3120,3632,3591,584,648,1608,776,616,3144,3656,656,1672,784,2696,3089,3720,1736,1800,2760,3272,3672,2144,2824,3336,3848,2888,3400,3912,3184,3528,4040,1154,1680,2192,2690,402,3728,1744,2256,1872,3280,474,2320,2384,3344,3856,2728,3408,3920,3458,3536,4048,1752,2264,2776,1776,3611,2328,2840,2288,3864,2904,3304,3928,3312,3971,4056,2336,2848,3360,2528,2912,3424,3040,3376,3552,3644,2920,3432,3944,3461,3560,4072,3462,3568,4080,3647]
private theorem ok0 : checkList 8 [0,1,2,6] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,713,777,617,3145,3657,1161,1225,1289,2697,913,3721,729,2137,2761,3273,3673,2145,2825,3337,3849,2889,3401,3913,3465,3977,3705,1169,1233,2193,1361,1201,3729,1241,2257,1369,3281,3674,2321,2385,3345,3857,2729,3409,3921,3473,3985,3769,1739,2265,2777,3275,987,2329,2841,2457,3865,2905,2969,3929,3313,3993,4043,2337,2849,3361,2361,2913,3425,2873,3489,3889,3897,2921,3433,3945,3497,4009,3961,3505,4017,4046,4047]
private theorem ok1 : checkList 8 [0,1,2,6] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,1298,1362,1202,3730,1746,1810,1874,3282,1498,1314,2722,3346,3858,2730,3410,3922,3474,3986,4050,1754,1818,2778,1946,1786,1826,2842,1954,3866,2906,2970,3930,3314,3994,4058,2324,2850,3362,3860,2914,3426,3042,3490,3554,3898,2922,3434,3946,3498,4010,4074,3506,4018,4082,4090]
private theorem ok2 : checkList 8 [0,1,2,6] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,1883,1947,1787,2331,2395,2459,3867,1899,3307,3931,3315,3995,4059,2339,2403,3363,2531,2411,3427,2539,3491,3555,3899,2909,3435,3947,3499,4011,4075,3507,4019,4083,4091]
private theorem ok3 : checkList 8 [0,1,2,6] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,2468,2532,2916,2980,3044,2484,3892,3900,2924,2988,3948,2996,4012,4076,3494,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,2,6] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3053,3501,3565,3069,3509,3573,3581,4079]
private theorem ok5 : checkList 8 [0,1,2,6] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,2,6] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,2,6] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,2,6] h := by
  apply table 8 [0,1,2,6] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,6] none ok7 hd hneed
#print axioms positive
end T8X0126
end Sun34.PaperC.Tables
