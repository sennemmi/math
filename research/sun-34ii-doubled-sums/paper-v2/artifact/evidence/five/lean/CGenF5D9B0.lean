import CGenF5Level8
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M74 : List V := [(1,0,0,0,0,0,0,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n74 : R M74 G := by
  apply branch u v required M74 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M47) (by rfl) n47
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M71) (by rfl) n71
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M72) (by rfl) n72
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M1473 : List V := [(1,0,0,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1473 : R M1473 G := by
  apply branch u v required M1473 false P19
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M963) (by rfl) n963
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M1101) (by rfl) n1101
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (target:=M1207) (by rfl) n1207
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M1297) (by rfl) n1297
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M1374) (by rfl) n1374
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,0],[0,0,1,0],[0,0,0,1]] (target:=M1472) (by rfl) n1472
def M1723 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1723 : R M1723 G := by
  apply branch u v required M1723 false P41
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,1,0],[1,0,0,1,-1]] (target:=M1684) (by rfl) n1684
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M1707) (by rfl) n1707
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1722) (by rfl) n1722
def M1824 : List V := [(1,0,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n1824 : R M1824 G := by
  exact symmetry u v required M1824 M795 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n795
def M2294 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2294 : R M2294 G := by
  apply branch u v required M2294 false P16
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[-1,-1,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M2221) (by rfl) n2221
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2246) (by rfl) n2246
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M2263) (by rfl) n2263
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2292) (by rfl) n2292
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M2298 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n2298 : R M2298 G := by
  exact symmetry u v required M2298 M1374 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n1374
def M2432 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2432 : R M2432 G := by
  apply branch u v required M2432 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[1,0,0,1,1],[1,0,0,1,0]] (target:=M2372) (by rfl) n2372
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0],[-3,3,1,-3,0],[-2,2,0,-1,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M2396) (by rfl) n2396
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,1]] (target:=M2421) (by rfl) n2421
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2431) (by rfl) n2431
def M2497 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,-2,0,0)]
theorem n2497 : R M2497 G := by
  apply branch u v required M2497 false P36
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M2449) (by rfl) n2449
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,1],[-1,0,-1,1,1],[-1,0,-1,0,1],[0,0,0,0,1]] (target:=M2476) (by rfl) n2476
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[-1,1,0,-1,0],[0,0,0,0,1]] (target:=M2494) (by rfl) n2494
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M2449) (by rfl) n2449
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,0] (by decide +kernel) (by rfl)
def M2625 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2625 : R M2625 G := by
  apply branch u v required M2625 false P19
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M2573) (by rfl) n2573
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M2596) (by rfl) n2596
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,1],[-1,0,1,-1,1],[0,0,0,0,1]] (target:=M2624) (by rfl) n2624
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,1],[-1,0,0,1,0]] (target:=M2573) (by rfl) n2573
def M2661 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2661 : R M2661 G := by
  apply branch u v required M2661 false P18
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,1],[1,-1,2,0,1],[1,-1,1,1,1],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M2630) (by rfl) n2630
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,1],[-1,0,1,0,1],[0,0,0,0,1]] (target:=M2660) (by rfl) n2660
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M2699 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2699 : R M2699 G := by
  apply branch u v required M2699 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[1,0,0,1,1],[1,0,0,1,0]] (target:=M2664) (by rfl) n2664
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0],[-3,3,1,-3,0],[-2,2,0,-1,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M2666) (by rfl) n2666
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2677) (by rfl) n2677
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M2698) (by rfl) n2698
def M2761 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,0,2,-2),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2761 : R M2761 G := by
  apply branch u v required M2761 false P38
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M2715) (by rfl) n2715
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,1],[-1,0,0,0,1],[-1,0,0,-1,1],[0,0,0,0,1]] (target:=M2741) (by rfl) n2741
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[-1,1,-1,0,0],[0,0,0,0,1]] (target:=M2758) (by rfl) n2758
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,-1,1,1],[1,0,-1,1,0]] (target:=M2715) (by rfl) n2715
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,0] (by decide +kernel) (by rfl)
def M3214 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,-2,2)]
theorem n3214 : R M3214 G := by
  apply branch u v required M3214 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,1],[1,-1,1,1,1],[0,0,0,1,0],[-1,1,0,-1,0],[-1,1,0,-1,-1]] (target:=M3139) (by rfl) n3139
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M3170) (by rfl) n3170
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[-1,0,1,-1,-1]] (target:=M3179) (by rfl) n3179
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,1],[0,0,0,0,1]] (target:=M3213) (by rfl) n3213
def M3463 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2)]
theorem n3463 : R M3463 G := by
  apply branch u v required M3463 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,-1,0,0]] (target:=M3435) (by rfl) n3435
  · exact castRows u v required _ [[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M3170) (by rfl) n3170
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M3445) (by rfl) n3445
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M3461) (by rfl) n3461
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1] (by decide +kernel) (by rfl)
def M3511 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2)]
theorem n3511 : R M3511 G := by
  apply branch u v required M3511 false P20
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M3482) (by rfl) n3482
  · exact castRows u v required _ [[1,0,0,0,1],[1,-1,1,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M3500) (by rfl) n3500
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M3501) (by rfl) n3501
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1],[-1,0,1,1,-1],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M3510) (by rfl) n3510
def M3916 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2)]
theorem n3916 : R M3916 G := by
  apply branch u v required M3916 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]] (target:=M3839) (by rfl) n3839
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M3872) (by rfl) n3872
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1],[1,-1,1,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M3912) (by rfl) n3912
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M3914) (by rfl) n3914
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
def M4363 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0)]
theorem n4363 : R M4363 G := by
  apply branch u v required M4363 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[0,0,1,0],[-1,-1,0,1],[-2,-2,0,1]] (target:=M3984) (by rfl) n3984
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M3986) (by rfl) n3986
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (target:=M4076) (by rfl) n4076
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,-1,1,1]] (target:=M4198) (by rfl) n4198
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M4253) (by rfl) n4253
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M4287) (by rfl) n4287
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,1],[0,0,0,1]] (target:=M4362) (by rfl) n4362
def M4389 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2)]
theorem n4389 : R M4389 G := by
  exact symmetry u v required M4389 M3482 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n3482
def M4840 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,2,0,2)]
theorem n4840 : R M4840 G := by
  apply branch u v required M4840 false P80
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[-1,0,-1,0,0]] (target:=M4751) (by rfl) n4751
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M4788) (by rfl) n4788
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,2,0,-1],[0,0,0,1,0],[-1,0,1,0,0],[1,0,-1,0,1]] (target:=M4811) (by rfl) n4811
  · exact castRows u v required _ [[1,1,0,-1,1],[-1,0,1,1,-1],[0,0,0,1,0],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M4839) (by rfl) n4839
def M4968 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,0,0,2,-2)]
theorem n4968 : R M4968 G := by
  apply branch u v required M4968 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M4965) (by rfl) n4965
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M4967) (by rfl) n4967
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M4989 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,-4,0,2),(0,0,0,0,6,-2,-4,0)]
theorem n4989 : R M4989 G := by
  apply branch u v required M4989 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[0,0,0,1,0,0],[-2,0,0,-2,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M4796) (by rfl) n4796
  · exact castRows u v required _ [[-2,1,0,0,-2,1],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-3,0,0,0,-3,2]] (target:=M4976) (by rfl) n4976
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-2,2,-2,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M4796) (by rfl) n4796
  · exact castRows u v required _ [[-2,3,0,-2,0,-1],[-1,1,1,-1,0,-1],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-3,3,0,-3,0,-1]] (target:=M4976) (by rfl) n4976
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[-2,2,1,0,-2,0],[0,0,0,1,0,0],[-2,2,0,0,-1,0],[-2,2,0,0,-2,1],[-3,3,0,0,-3,1]] (target:=M4988) (by rfl) n4988
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,-1] (by decide +kernel) (by rfl)
def M5058 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,-2,2)]
theorem n5058 : R M5058 G := by
  apply branch u v required M5058 false P10
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[-1,-1,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M5010) (by rfl) n5010
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,0],[0,0,0,0,1]] (target:=M5032) (by rfl) n5032
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,1],[1,-1,1,1,1],[0,0,0,1,0],[-1,1,0,-1,0],[-1,1,0,-1,-1]] (target:=M5036) (by rfl) n5036
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M5046) (by rfl) n5046
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,1],[0,0,0,1,0],[1,0,-1,1,1],[0,0,0,0,1]] (target:=M5057) (by rfl) n5057
  · exact castRows u v required _ [[1,1,-1,0,0],[1,0,0,0,0],[0,0,0,1,0],[-1,0,1,0,1],[-1,0,1,0,0]] (target:=M5036) (by rfl) n5036
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,1] (by decide +kernel) (by rfl)
def M5111 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-6,2)]
theorem n5111 : R M5111 G := by
  apply branch u v required M5111 false P20
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[2,2,0,0,0,-1]] (target:=M5097) (by rfl) n5097
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[2,0,2,0,0,1],[1,0,1,0,0,0]] (target:=M5100) (by rfl) n5100
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,1,0,1],[0,0,0,1,0,0],[1,-1,0,1,1,1],[-2,2,0,-2,0,-1],[-1,1,0,-1,0,-1]] (target:=M5100) (by rfl) n5100
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M5110) (by rfl) n5110
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[2,0,0,-2,2,-1]] (target:=M5097) (by rfl) n5097
def M5324 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,-2,-2,0)]
theorem n5324 : R M5324 G := by
  apply branch u v required M5324 false P20
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[1,1,0,1,-1],[1,1,0,0,0],[2,2,0,0,-1]] (target:=M5219) (by rfl) n5219
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (target:=M5254) (by rfl) n5254
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5267) (by rfl) n5267
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M5321) (by rfl) n5321
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,1] (by decide +kernel) (by rfl)
def M5441 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-2,-2,0)]
theorem n5441 : R M5441 G := by
  apply branch u v required M5441 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[1,-1,1,0,1],[2,-2,2,0,1]] (target:=M5219) (by rfl) n5219
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5417) (by rfl) n5417
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5440) (by rfl) n5440
def M5567 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2)]
theorem n5567 : R M5567 G := by
  apply branch u v required M5567 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[2,-2,1,2,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M5524) (by rfl) n5524
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M5543) (by rfl) n5543
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M5559) (by rfl) n5559
  · exact castRows u v required _ [[1,1,0,-1,1],[2,0,1,-2,2],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M5566) (by rfl) n5566
def M5856 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,-2,0,2,2),(0,0,0,1,0,0,0,2)]
theorem n5856 : R M5856 G := by
  apply branch u v required M5856 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,1,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M5840) (by rfl) n5840
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M5855) (by rfl) n5855
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2] (by decide +kernel) (by rfl)
def M5899 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,0,-2)]
theorem n5899 : R M5899 G := by
  apply branch u v required M5899 false P14
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[1,1,0,1,-1],[1,1,0,0,0],[2,2,0,0,-1]] (target:=M5860) (by rfl) n5860
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (target:=M5884) (by rfl) n5884
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5895) (by rfl) n5895
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M5896) (by rfl) n5896
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,1] (by decide +kernel) (by rfl)
def M5900 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2)]
theorem n5900 : R M5900 G := by
  exact symmetry u v required M5900 M5670 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]] (by rfl) n5670
def M5953 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,0,2)]
theorem n5953 : R M5953 G := by
  apply branch u v required M5953 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M5904) (by rfl) n5904
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-2,2,-1,0,0],[-1,1,-1,1,0],[-1,1,-1,0,1],[1,-1,1,0,0]] (target:=M5921) (by rfl) n5921
  · exact castRows u v required _ [[1,0,0,1,0],[2,-2,1,2,0],[1,-1,0,2,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M5937) (by rfl) n5937
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M5952) (by rfl) n5952
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
def M6307 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,6,-2,-2,-2)]
theorem n6307 : R M6307 G := by
  apply branch u v required M6307 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,1],[0,0,0,0,1]] (target:=M6237) (by rfl) n6237
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M6276) (by rfl) n6276
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M6305) (by rfl) n6305
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
def M6338 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,0,2),(0,0,0,0,4,0,-2,-2)]
theorem n6338 : R M6338 G := by
  apply branch u v required M6338 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M6310) (by rfl) n6310
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M6312) (by rfl) n6312
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M6320) (by rfl) n6320
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M6321) (by rfl) n6321
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M6336) (by rfl) n6336
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M6340 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-2,-2,6),(0,0,0,0,2,0,0,-2)]
theorem n6340 : R M6340 G := by
  exact symmetry u v required M6340 M1953 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n1953
def M6431 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,-2,0)]
theorem n6431 : R M6431 G := by
  apply branch u v required M6431 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M5860) (by rfl) n5860
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6429) (by rfl) n6429
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M6077) (by rfl) n6077
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M6446 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,-2,0)]
theorem n6446 : R M6446 G := by
  apply branch u v required M6446 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[1,0,1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M6439) (by rfl) n6439
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,0,1,0,0],[1,0,-1,1,1,1],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M6444) (by rfl) n6444
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M6445) (by rfl) n6445
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M6530 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n6530 : R M6530 G := by
  apply branch u v required M6530 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6496) (by rfl) n6496
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6510) (by rfl) n6510
  · exact castRows u v required _ [[1,1,-1,1,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[-2,0,2,-2,-1]] (target:=M6513) (by rfl) n6513
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6529) (by rfl) n6529
def M6648 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n6648 : R M6648 G := by
  apply branch u v required M6648 false P48
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,1],[-2,-2,1,0,2],[-2,-2,0,1,2],[1,1,0,0,-1],[0,0,0,0,1]] (target:=M6559) (by rfl) n6559
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-2,2,-2,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M6571) (by rfl) n6571
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6603) (by rfl) n6603
  · exact castRows u v required _ [[-1,2,0,-1,0],[-2,2,1,-2,0],[-2,2,0,-1,0],[1,-1,0,1,0],[0,0,0,0,1]] (target:=M6645) (by rfl) n6645
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M6756 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,-2,-2,2)]
theorem n6756 : R M6756 G := by
  apply branch u v required M6756 false P62
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-2,-2,1,0,0],[-2,-2,0,1,0],[-2,-2,0,0,1],[1,1,0,0,0]] (target:=M6724) (by rfl) n6724
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M6745) (by rfl) n6745
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0],[-2,0,3,-2,0],[-2,0,2,-1,0],[-2,0,2,-2,1],[1,0,-1,1,0]] (target:=M6724) (by rfl) n6724
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,-1],[0,0,0,1,0],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M6755) (by rfl) n6755
def M6908 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,-2,2,0,2)]
theorem n6908 : R M6908 G := by
  apply branch u v required M6908 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1],[2,0,1,0,2],[0,0,0,1,0],[-1,0,0,0,0],[-1,0,0,0,-1]] (target:=M6820) (by rfl) n6820
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,-1,1,0,1],[0,0,0,1,0],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M6852) (by rfl) n6852
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M6879) (by rfl) n6879
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M6907) (by rfl) n6907
def M6958 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,-1,2,0,0,-2),(0,0,0,0,0,2,-2,0)]
theorem n6958 : R M6958 G := by
  apply branch u v required M6958 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[1,0,1,0,0],[0,0,0,0,1]] (target:=M6923) (by rfl) n6923
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,0],[0,0,0,0,1]] (target:=M6933) (by rfl) n6933
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M6957) (by rfl) n6957
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M6923) (by rfl) n6923
def M7046 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,2,0,-2,2)]
theorem n7046 : R M7046 G := by
  apply branch u v required M7046 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M7026) (by rfl) n7026
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M7035) (by rfl) n7035
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[1,0,-1,1,1],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M7045) (by rfl) n7045
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,1],[1,0,0,0,1],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M7026) (by rfl) n7026
def M7088 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7088 : R M7088 G := by
  apply branch u v required M7088 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,-1,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7071) (by rfl) n7071
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,-1,1,1],[-1,1,-1,0,1],[0,0,0,0,1]] (target:=M7072) (by rfl) n7072
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,-1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5010) (by rfl) n5010
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7087) (by rfl) n7087
def M7197 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,2,-2)]
theorem n7197 : R M7197 G := by
  apply branch u v required M7197 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,-1,1,0,0]] (target:=M7124) (by rfl) n7124
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,1],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[-1,0,1,-1,-1]] (target:=M7163) (by rfl) n7163
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M7175) (by rfl) n7175
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,1],[0,0,0,0,1]] (target:=M7196) (by rfl) n7196
def M7241 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,-2,2,-2)]
theorem n7241 : R M7241 G := by
  apply branch u v required M7241 false P19
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0],[2,0,1,0,2,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M7235) (by rfl) n7235
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1],[2,0,-1,2,0,-2],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,2],[-1,0,1,-1,0,1]] (target:=M7235) (by rfl) n7235
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,2],[-1,0,1,0,-1,1]] (target:=M7240) (by rfl) n7240
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M7336 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,2,-2)]
theorem n7336 : R M7336 G := by
  apply branch u v required M7336 false P10
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[2,2,1,0,0],[0,0,0,1,0],[1,1,0,0,1],[-1,-1,0,0,0]] (target:=M7276) (by rfl) n7276
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M7304) (by rfl) n7304
  · exact castRows u v required _ [[1,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M7321) (by rfl) n7321
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,-1],[2,0,-1,2,2],[0,0,0,1,0],[1,0,-1,1,2],[-1,0,1,-1,-1]] (target:=M7276) (by rfl) n7276
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M7334) (by rfl) n7334
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
def M7451 : List V := [(1,0,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-2,2,-2)]
theorem n7451 : R M7451 G := by
  apply branch u v required M7451 false P10
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[1,1,0,1,0],[1,1,0,0,1],[-1,-1,0,0,0]] (target:=M7087) (by rfl) n7087
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[-1,0,0,-1,0]] (target:=M7411) (by rfl) n7411
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7430) (by rfl) n7430
  · exact castRows u v required _ [[1,0,1,0,1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M7431) (by rfl) n7431
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7450) (by rfl) n7450
  · exact castRows u v required _ [[-1,1,1,-1,1],[0,0,1,0,0],[1,0,-1,2,-1],[1,0,-1,1,0],[-1,0,1,-1,1]] (target:=M7087) (by rfl) n7087
def M7650 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0)]
theorem n7650 : R M7650 G := by
  apply branch u v required M7650 false P9
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0],[0,0,1,0,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M7581) (by rfl) n7581
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M7604) (by rfl) n7604
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[1,0,-1,1,1],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M7618) (by rfl) n7618
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M7649) (by rfl) n7649
def M7830 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7830 : R M7830 G := by
  apply branch u v required M7830 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,-1],[0,0,1,0,0],[1,-1,1,1,-1],[-1,1,-1,0,1],[0,0,0,0,1]] (target:=M7804) (by rfl) n7804
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,1],[0,0,0,0,1]] (target:=M7808) (by rfl) n7808
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M7829) (by rfl) n7829
#print axioms n74
end Sun34.PaperC.Five
