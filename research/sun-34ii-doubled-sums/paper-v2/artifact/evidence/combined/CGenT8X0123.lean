import CGenLocalTable
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Sun34.PaperC.Tables
namespace T8X0123
private def w0 : List Nat := [0,512,1024,1536,2048,320,48,7,576,1088,1600,2112,832,560,3648,1152,1664,2176,1344,3088,3712,1728,2240,1856,3096,3776,2304,352,3104,3840,360,3112,3904,3120,496,63,584,1096,1608,2120,840,3144,968,1160,1672,2184,1352,3208,1480,1736,2248,1864,3272,1992,2312,864,3336,2504,872,3400,3688,3184,3696,3655,1168,1680,2192,1360,3216,3728,1744,2256,1872,3280,3792,2320,2216,3344,3856,1384,3408,3920,3248,3760,4048,1752,2264,1880,3288,3800,2328,1888,3352,3864,2883,3416,3928,3312,3824,4056,2336,2820,3360,3872,2884,3424,3936,3376,3888,4064,2885,3432,3944,3125,3973,4072,3126,3974,4080,511]
private theorem ok0 : checkList 8 [0,1,2,3] none ((hists 8 3 0).map (0 :: ·)) w0 = true := by decide +kernel
private def w1 : List Nat := [585,1097,1609,2121,2633,905,633,1161,1673,2185,2697,1417,1145,1737,2249,2761,1929,3673,2313,2825,2441,3681,2889,937,3689,945,3697,3705,1169,1681,2193,2705,1425,3729,1745,2257,2769,1937,3793,2321,2833,2449,3857,2897,1449,3921,1457,3985,3769,1753,2265,2777,1945,3801,2329,2841,2457,3865,2905,2801,3929,1969,3993,3833,2337,2849,2465,3873,2913,2473,3937,3468,4001,3897,2921,3405,3945,3469,4009,3961,3470,4017,3710,3711]
private theorem ok1 : checkList 8 [0,1,2,3] none ((hists 8 3 1).map (1 :: ·)) w1 = true := by decide +kernel
private def w2 : List Nat := [1170,1682,2194,2706,3218,1490,1746,2258,2770,3282,2002,2322,2834,3346,2514,2898,3410,3026,3474,1522,1530,1754,2266,2778,3290,2010,2330,2842,3354,2522,2906,3418,3034,3482,2034,2042,2338,2850,3362,2530,2914,3426,3042,3490,3386,2554,2922,3434,3050,3498,3058,4053,3506,3990,4054,4055]
private theorem ok2 : checkList 8 [0,1,2,3] none ((hists 8 3 2).map (2 :: ·)) w2 = true := by decide +kernel
private def w3 : List Nat := [1755,2267,2779,3291,3803,2331,2843,3355,3867,2907,3419,3931,3483,3995,4059,2339,2851,3363,3875,2915,3427,3939,3491,4003,4067,2923,3435,3947,3499,4011,4075,3507,4019,4083,4091]
private theorem ok3 : checkList 8 [0,1,2,3] none ((hists 8 3 3).map (3 :: ·)) w3 = true := by decide +kernel
private def w4 : List Nat := [2340,2852,3364,3876,2916,3428,3940,3492,4004,4068,2924,3436,3948,3500,4012,4076,3508,4020,4084,4092]
private theorem ok4 : checkList 8 [0,1,2,3] none ((hists 8 3 4).map (4 :: ·)) w4 = true := by decide +kernel
private def w5 : List Nat := [2925,3437,3949,3501,4013,4077,3509,4021,4085,4093]
private theorem ok5 : checkList 8 [0,1,2,3] none ((hists 8 3 5).map (5 :: ·)) w5 = true := by decide +kernel
private def w6 : List Nat := [3510,4022,4086,4094]
private theorem ok6 : checkList 8 [0,1,2,3] none ((hists 8 3 6).map (6 :: ·)) w6 = true := by decide +kernel
private def w7 : List Nat := [4095]
private theorem ok7 : checkList 8 [0,1,2,3] none ((hists 8 3 7).map (7 :: ·)) w7 = true := by decide +kernel
theorem positive (h : List Nat) (hs : h.Pairwise (·≤·)) (hb : ∀ i∈h, i<8) (hn : h.length=4) (need : needed 8 none h=true) : Fits 8 [0,1,2,3] h := by
  apply table 8 [0,1,2,3] none 3 rfl _ h hs hb hn need
  intro i; fin_cases i
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok0 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok1 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok2 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok3 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok4 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok5 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok6 hd hneed
  · exact fun _ hd hneed => check_sound 8 [0,1,2,3] none ok7 hd hneed
#print axioms positive
end T8X0123
end Sun34.PaperC.Tables
