import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0146
private def w0 : List Nat := [0,512,16,192,2048,2560,384,3584,576,640,1544,2112,2624,3136,960,1026,1552,2176,2688,3200,3712,216,2240,2752,3264,3776,2080,2592,416,2496,2600,2944,3624,3456,3968,4032,584,648,1608,265,2632,3144,968,656,1672,2128,2696,3208,3720,1736,2136,2760,3272,3784,2081,864,928,992,2888,3400,3912,3184,3528,4040,1154,1680,2192,2690,3216,3728,1744,2256,2712,3280,3792,2208,2384,3232,3842,2602,3408,3920,3472,3984,4034,1752,2264,2776,1944,3800,2272,2392,3296,2520,2904,2968,3928,1968,3992,4056,2308,2400,420,2528,2912,3424,2536,3488,3552,4036,2920,3432,3944,3496,4008,4072,3504,4016,4080,4039]
private theorem ok0 : checkList 8 [0,1,4,6] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,601,777,2633,3145,969,1161,1225,2129,2697,3209,3721,1611,2137,2761,3273,3785,801,2825,3337,3849,2665,3177,1001,3185,3529,4041,1169,1233,2193,850,3217,3729,1241,2257,2713,3281,3793,2321,2721,3345,3857,2666,1449,1513,3473,3985,3769,1739,2265,2777,3275,3801,2329,2841,3297,3865,2793,2969,3817,3187,3993,4057,2337,2849,3361,2529,2857,2977,3881,3489,3553,2553,2893,2985,1005,3497,4009,4073,3505,4017,4081,4089]
private theorem ok1 : checkList 8 [0,1,4,6] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,1186,1362,3218,3730,1746,1810,2714,3282,3794,2196,2722,3346,3858,1386,3410,3922,3250,3762,3770,1754,1818,2778,1435,3802,1826,2842,3298,3866,2906,3306,3930,3251,2034,4058,2324,2850,3362,3860,2914,3426,3882,3378,3554,3772,2922,3434,3946,3442,3562,4074,3478,3570,4082,4090]
private theorem ok2 : checkList 8 [0,1,4,6] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,1771,1947,3803,2331,2395,3299,3867,2781,3307,3931,1971,3995,3835,2339,2403,3363,2020,2411,3427,3883,3491,3891,3836,2909,3435,3947,3499,4011,3963,3507,4019,4027,4063]
private theorem ok3 : checkList 8 [0,1,4,6] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,2356,2532,2916,2980,3884,3366,3892,2556,2924,2988,3948,2996,4012,4076,3494,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,4,6] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,2941,3501,3565,3951,3509,3573,3581,4079]
private theorem ok5 : checkList 8 [0,1,4,6] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,4,6] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,4,6] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,4,6] h := by
  apply table 8 [0,1,4,6] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,4,6] none ok7 hd hneed
#print axioms positive
end T8X0146
end Sun34.PaperC.Tables
