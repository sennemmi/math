import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0246
private def w0 : List Nat := [0,512,0,1536,0,2560,0,3584,576,640,1600,2056,2624,3136,960,0,1664,0,2688,3200,3712,1728,2072,2752,3264,3776,2080,2592,0,3616,2880,3392,3904,0,3520,4032,584,648,1608,2120,840,3144,632,656,1672,2184,2640,3208,3720,1736,2248,856,3272,3784,2144,2376,3168,992,2664,3400,3912,3464,3976,1016,0,1680,2192,2704,0,3728,1744,2256,2768,1936,3792,0,2384,0,2512,2896,2960,3920,0,3984,4048,1752,2264,2776,3288,2008,2272,2392,3296,2520,2904,3416,2024,3480,3544,3832,0,2400,0,2528,2912,3424,3936,3488,4000,4064,2920,3432,3944,3496,4008,4072,0,3512,4024,4088]
private theorem ok0 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,0,2121,0,3145,0,1161,1225,2185,2641,3209,3721,0,2249,0,3273,3785,2313,2657,3337,3849,2665,3177,0,3465,3977,0,1169,1233,2193,2705,1425,3729,1241,2257,2769,3225,3793,2321,2833,1441,3857,2729,2961,3753,3249,3985,4049,0,2265,2777,3289,0,2329,2841,3353,2521,0,2969,0,3481,3545,0,2337,2849,3361,3873,2857,2977,3881,3489,4001,4065,0,2985,0,3497,4009,4073,3505,4017,4081,0]
private theorem ok1 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,0,2706,0,3730,1746,1810,2770,3226,3794,0,2834,0,3858,2898,3242,3922,3250,3762,4050,1754,1818,2778,3290,2010,1826,2842,3354,3810,2906,3418,2026,3314,3546,3834,0,2850,3362,3874,2914,3426,3938,0,3554,4066,2922,3434,3946,3442,3562,4074,0,3570,4082,4090]
private theorem ok2 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,0,3291,0,2331,2395,3355,3811,0,3419,0,3483,3827,3835,2339,2403,3363,3875,2411,3427,3939,3491,4003,3899,0,3435,3947,3499,4011,0,3507,4019,4027,0]
private theorem ok3 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,0,3876,2916,2980,3940,0,4004,4068,2924,2988,3948,2996,4012,4076,0,4020,4084,4092]
private theorem ok4 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,0,3501,3565,0,3509,3573,3581,0]
private theorem ok5 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,2,4,6] (some [Slot.quad]) ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 (some [Slot.quad]) h=true) : Fits 8 [0,2,4,6] h := by
  apply table 8 [0,2,4,6] (some [Slot.quad]) 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,2,4,6] (some [Slot.quad]) ok7 hd hneed
#print axioms positive
end T8X0246
end Sun34.PaperC.Tables
