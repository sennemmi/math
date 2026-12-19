import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0136
private def w0 : List Nat := [0,512,128,24,2048,5,3072,3584,576,640,704,2112,2624,3080,3648,144,152,2176,2688,3200,464,1560,2240,2752,3264,3776,2304,2816,3328,3840,325,3112,3008,3120,3520,4032,584,648,1608,608,2632,904,3656,656,1672,2128,2696,3208,3664,1736,1800,2760,3272,3784,2144,2824,3336,3848,2664,2952,3688,3464,3976,3641,1154,1680,2192,2690,3216,186,1744,2256,2712,3280,3792,2320,2216,3344,3856,2728,3240,3906,3472,3984,4048,1752,2264,2776,1776,3800,2328,2840,2456,3864,2757,2968,3032,3312,3992,4056,2336,2848,3360,3844,2856,2976,3040,3488,3552,4036,2885,2984,3048,3496,4008,4072,3504,4016,4080,4039]
private theorem ok0 : checkList 8 [0,1,3,6] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,713,609,2633,590,3657,1161,1225,1289,2697,3209,3665,729,737,2761,3273,3785,2145,2825,3337,3849,2889,3401,3913,910,3697,3705,1169,1233,2193,1193,3217,1489,1241,2257,2713,3281,3793,2321,2385,3345,3857,2729,3409,3921,3249,3537,4049,1739,2265,2777,3275,3801,2329,2841,3297,3865,2905,2801,3929,3313,3825,4057,2337,2849,3361,2361,2913,3425,3041,3342,3553,3897,2921,3433,3945,3441,3561,4073,3470,3569,4081,4089]
private theorem ok1 : checkList 8 [0,1,3,6] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,1298,1194,3218,1175,1746,1810,1874,3282,3794,1314,1322,3346,3858,2730,3410,3922,3474,3986,1495,1754,1818,2778,1778,3802,1826,2842,3298,3866,2906,2970,3930,3314,3994,3834,2324,2850,3362,3860,2914,3426,3882,3490,3386,3898,2922,3434,3946,3498,4010,3927,3506,4018,4026,4055]
private theorem ok2 : checkList 8 [0,1,3,6] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,1883,1779,3803,2331,2395,2459,3867,1899,1907,3931,3315,3995,4059,2339,2403,3363,2363,2411,3427,3883,3491,3555,3899,2909,3435,3947,3499,4011,4075,3507,4019,4083,4091]
private theorem ok3 : checkList 8 [0,1,3,6] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,2468,2364,2916,2980,3044,2484,2492,3900,2924,2988,3948,2996,4012,4076,3494,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,3,6] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3053,3501,3565,3069,3509,3573,3581,4079]
private theorem ok5 : checkList 8 [0,1,3,6] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,3,6] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,3,6] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,3,6] h := by
  apply table 8 [0,1,3,6] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,3,6] none ok7 hd hneed
#print axioms positive
end T8X0136
end Sun34.PaperC.Tables
