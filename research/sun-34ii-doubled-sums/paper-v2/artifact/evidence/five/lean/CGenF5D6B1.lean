import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M2270 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n2270 : R M2270 G := by
  apply branch u v required M2270 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[0,0,1,0,0,0,0,0],[2,0,0,1,2,-2,0,0],[1,0,0,0,2,-1,0,0],[2,0,0,0,2,-1,0,0],[2,0,0,0,2,-2,1,0],[3,0,0,0,3,-3,0,1],[1,0,0,0,1,-1,0,0]] (target:=M2268) (by rfl) n2268
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,-4,0,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M2314 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2314 : R M2314 G := by
  apply branch u v required M2314 false P44
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,-1],[1,0,-1,1,0,1,-1],[1,0,-1,1,0,0,0],[1,0,-1,1,0,0,-1]] (target:=M2311) (by rfl) n2311
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M2313) (by rfl) n2313
def M2350 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,0,0)]
theorem n2350 : R M2350 G := by
  apply branch u v required M2350 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M2336) (by rfl) n2336
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M2344) (by rfl) n2344
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M2369 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2369 : R M2369 G := by
  exact symmetry u v required M2369 M1809 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n1809
def M2396 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2396 : R M2396 G := by
  apply branch u v required M2396 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[1,0,1,0,-1,0]] (target:=M2382) (by rfl) n2382
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2394) (by rfl) n2394
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M2408 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-4),(0,0,0,0,0,8,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2408 : R M2408 G := by
  apply branch u v required M2408 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,2,1,0,2,-2,-2],[1,1,0,1,1,-1,-1],[2,2,0,0,3,-2,-2],[2,2,0,0,2,-1,-2],[1,1,0,0,1,-1,0],[1,1,0,0,1,-1,-1]] (target:=M2399) (by rfl) n2399
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2404) (by rfl) n2404
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M2413 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,8,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2413 : R M2413 G := by
  exact symmetry u v required M2413 M1873 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-2],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1873
def M2446 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-4),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n2446 : R M2446 G := by
  apply branch u v required M2446 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[1,0,0,1,0,0,1],[1,0,0,1,0,0,0]] (target:=M2439) (by rfl) n2439
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,0],[1,-1,0,1,0,0,1],[2,-2,0,2,0,0,1]] (target:=M2445) (by rfl) n2445
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-2,1,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M2460 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-4,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,0)]
theorem n2460 : R M2460 G := by
  apply branch u v required M2460 false P103
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M2456) (by rfl) n2456
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2470 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n2470 : R M2470 G := by
  apply branch u v required M2470 false P27
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,-8,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,-1,1,0,1,0]] (target:=M2469) (by rfl) n2469
def M2494 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,0,0)]
theorem n2494 : R M2494 G := by
  apply branch u v required M2494 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[1,0,0,1,0,1],[1,0,0,1,0,0]] (target:=M2484) (by rfl) n2484
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[3,0,1,-3,3,0],[2,0,0,-1,2,0],[2,0,0,-2,3,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M2493) (by rfl) n2493
def M2525 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-6,2,0),(0,0,0,1,0,-4,0,0),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,0,2)]
theorem n2525 : R M2525 G := by
  apply branch u v required M2525 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,0],[-1,1,0,0,0,-1,0],[-1,1,0,-1,1,-1,0],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M2523) (by rfl) n2523
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M2548 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,2,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2548 : R M2548 G := by
  apply branch u v required M2548 false P78
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2543) (by rfl) n2543
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,0,0] (by decide +kernel) (by rfl)
def M2567 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,-2,-2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2567 : R M2567 G := by
  apply branch u v required M2567 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[-2,0,2,-2,1,0,1],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[-2,0,2,-2,0,0,1]] (target:=M2563) (by rfl) n2563
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M2565) (by rfl) n2565
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M2587 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n2587 : R M2587 G := by
  apply branch u v required M2587 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,-2,0,0],[0,0,1,0,0,0,0,0],[1,0,1,1,0,-1,0,0],[1,0,1,0,1,-1,0,0],[1,0,1,0,0,0,0,0],[1,0,1,0,0,-1,1,0],[3,0,3,0,0,-3,0,1],[1,0,1,0,0,-1,0,0]] (target:=M2583) (by rfl) n2583
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,6,-3] (by decide +kernel) (by rfl)
def M2595 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2595 : R M2595 G := by
  apply branch u v required M2595 false P41
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,0],[0,0,0,0,0,0,1]] (target:=M2593) (by rfl) n2593
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M2615 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,4,2,-4),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n2615 : R M2615 G := by
  apply branch u v required M2615 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,1,1,0,-1],[2,0,0,2,0,1,-2],[2,0,0,2,0,0,-1],[3,0,0,3,0,0,-2]] (target:=M2606) (by rfl) n2606
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,0,-1],[0,0,1,0,0,0,0],[1,-1,0,2,0,0,-1],[2,-2,0,2,1,0,-1],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[3,-3,0,3,0,0,-1]] (target:=M2614) (by rfl) n2614
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,-1],[1,-1,0,0,2,0,0],[2,-2,0,0,2,1,0],[2,-2,0,0,2,0,1],[3,-3,0,0,3,0,1]] (target:=M2606) (by rfl) n2606
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M2623 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2623 : R M2623 G := by
  apply branch u v required M2623 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,1],[-2,0,0,-2,1,0,2],[-1,0,0,-1,0,1,1],[-1,0,0,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M2620) (by rfl) n2620
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M2660 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,0,0)]
theorem n2660 : R M2660 G := by
  apply branch u v required M2660 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M2643) (by rfl) n2643
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M2655) (by rfl) n2655
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M2688 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-4),(0,0,0,0,0,8,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2688 : R M2688 G := by
  apply branch u v required M2688 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,2,1,0,2,-2,-2],[1,1,0,1,1,-1,-1],[2,2,0,0,3,-2,-2],[2,2,0,0,2,-1,-2],[1,1,0,0,1,-1,0],[1,1,0,0,1,-1,-1]] (target:=M2680) (by rfl) n2680
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2683) (by rfl) n2683
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,-3,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M2691 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,0,-4),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2691 : R M2691 G := by
  exact symmetry u v required M2691 M1933 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-2],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1933
def M2713 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,2,2,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n2713 : R M2713 G := by
  apply branch u v required M2713 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,1,0],[1,0,1,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M2705) (by rfl) n2705
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,0],[1,-1,1,0,0,0,1],[2,-2,2,0,0,0,1]] (target:=M2711) (by rfl) n2711
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,0,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,2,-3] (by decide +kernel) (by rfl)
def M2726 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-4,0,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,0)]
theorem n2726 : R M2726 G := by
  apply branch u v required M2726 false P103
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M2723) (by rfl) n2723
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2735 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n2735 : R M2735 G := by
  apply branch u v required M2735 false P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,-8,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,0,1,0]] (target:=M2734) (by rfl) n2734
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
def M2758 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-4,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,0,0)]
theorem n2758 : R M2758 G := by
  apply branch u v required M2758 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M2748) (by rfl) n2748
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[2,0,-1,0,2,0],[3,0,-3,1,3,0],[2,0,-2,0,3,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M2757) (by rfl) n2757
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M2787 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,6,0,-4)]
theorem n2787 : R M2787 G := by
  apply branch u v required M2787 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,1],[-3,3,1,-3,0,0,2],[-1,1,0,0,0,0,0],[-2,2,0,-2,1,0,1],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,1],[-3,3,0,-3,0,0,2]] (target:=M2785) (by rfl) n2785
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M2795 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-6,2,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,0),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,0,2)]
theorem n2795 : R M2795 G := by
  apply branch u v required M2795 false P13
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,0],[-1,1,-1,1,0,-1,0],[-1,1,-1,0,1,-1,0],[-1,1,-1,0,0,0,0],[-1,1,-1,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M2793) (by rfl) n2793
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2806 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,2,-4,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2806 : R M2806 G := by
  apply branch u v required M2806 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,0,1],[-1,0,0,-1,0,1,0],[-1,0,0,-1,0,0,1],[-2,0,0,-2,0,0,1]] (target:=M2802) (by rfl) n2802
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,-1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M2805) (by rfl) n2805
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M2941 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2941 : R M2941 G := by
  apply branch u v required M2941 false P83
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2919) (by rfl) n2919
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2930) (by rfl) n2930
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2940) (by rfl) n2940
def M2955 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n2955 : R M2955 G := by
  apply branch u v required M2955 false P17
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[2,0,0,-2,2,1,0],[0,0,0,0,0,0,1]] (target:=M2954) (by rfl) n2954
def M2985 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2985 : R M2985 G := by
  apply branch u v required M2985 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,-1],[0,0,0,0,0,1]] (target:=M2976) (by rfl) n2976
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M2984) (by rfl) n2984
  · exact castRows u v required _ [[1,1,-1,1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,1],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M2961) (by rfl) n2961
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M3131 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-4,0,0)]
theorem n3131 : R M3131 G := by
  apply branch u v required M3131 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M3123) (by rfl) n3123
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M3130) (by rfl) n3130
def M3134 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-4,2,2),(0,0,0,0,4,-4,0,0)]
theorem n3134 : R M3134 G := by
  apply branch u v required M3134 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M3123) (by rfl) n3123
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M3133) (by rfl) n3133
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M3170 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,-2,2)]
theorem n3170 : R M3170 G := by
  apply branch u v required M3170 false P53
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M3149) (by rfl) n3149
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M3157) (by rfl) n3157
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-1,1,0,0,-1,-1]] (target:=M3157) (by rfl) n3157
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-1,0,1,0,-1,-1]] (target:=M3168) (by rfl) n3168
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,1] (by decide +kernel) (by rfl)
def M3194 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,-4,2)]
theorem n3194 : R M3194 G := by
  apply branch u v required M3194 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-1,1,0,0,-1,0,-1]] (target:=M3192) (by rfl) n3192
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M3232 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n3232 : R M3232 G := by
  apply branch u v required M3232 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M3224) (by rfl) n3224
  · exact castRows u v required _ [[1,0,0,1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,-1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M3230) (by rfl) n3230
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M2984) (by rfl) n2984
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M3259 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,0,2,-4,2)]
theorem n3259 : R M3259 G := by
  apply branch u v required M3259 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M3244) (by rfl) n3244
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M3245) (by rfl) n3245
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M3258) (by rfl) n3258
def M3283 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,0,2,0,-2)]
theorem n3283 : R M3283 G := by
  exact symmetry u v required M3283 M2902 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n2902
def M3288 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n3288 : R M3288 G := by
  exact symmetry u v required M3288 M3179 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n3179
def M3291 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n3291 : R M3291 G := by
  exact symmetry u v required M3291 M3230 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3230
def M3301 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n3301 : R M3301 G := by
  apply branch u v required M3301 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,-1],[-1,0,2,0,-1,1,-1],[0,0,0,1,0,0,0],[-1,0,1,0,0,1,-1],[-1,0,1,0,-1,2,-1],[-1,0,1,0,-1,1,0],[-2,0,2,0,-2,2,-1]] (target:=M3300) (by rfl) n3300
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3350 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,2,-2)]
theorem n3350 : R M3350 G := by
  apply branch u v required M3350 false P39
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,-1,0,0,1,1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M3328) (by rfl) n3328
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M3339) (by rfl) n3339
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0],[1,-1,1,1,0,0],[0,0,0,1,0,0],[2,-2,0,2,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M3348) (by rfl) n3348
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M3328) (by rfl) n3328
def M3375 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-4,0,2)]
theorem n3375 : R M3375 G := by
  apply branch u v required M3375 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,0],[1,-1,1,0,1,0],[0,0,0,0,0,1],[-1,1,-1,0,0,0]] (target:=M2976) (by rfl) n2976
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M3364) (by rfl) n3364
  · exact castRows u v required _ [[1,1,-1,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M3374) (by rfl) n3374
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M3417 : List V := [(1,0,0,0,0,-2,2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,2,-2,-2)]
theorem n3417 : R M3417 G := by
  apply branch u v required M3417 false P44
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,-1],[0,0,0,0,0,1],[-1,-1,0,0,0,1]] (target:=M3394) (by rfl) n3394
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1],[1,0,1,1,0,-1],[0,0,0,1,0,0],[2,0,0,2,1,-2],[1,0,0,1,0,0],[-1,0,0,-1,0,1]] (target:=M3405) (by rfl) n3405
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M3414) (by rfl) n3414
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[1,0,0,-1,1,0]] (target:=M3394) (by rfl) n3394
def M3432 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n3432 : R M3432 G := by
  exact symmetry u v required M3432 M958 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,2,-1],[0,0,0,1,0,3,-2],[0,1,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,3,-2],[0,0,0,0,0,3,-2],[0,0,0,0,0,5,-3]] (by rfl) n958
def M3442 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-4,-2)]
theorem n3442 : R M3442 G := by
  apply branch u v required M3442 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[2,0,1,-2,2,-2,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,0,0,-2,2,-1,1],[1,0,0,-1,1,-1,1],[3,0,0,-3,3,-3,2]] (target:=M3300) (by rfl) n3300
def M3448 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n3448 : R M3448 G := by
  exact symmetry u v required M3448 M2954 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n2954
def M3474 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-4,2)]
theorem n3474 : R M3474 G := by
  exact symmetry u v required M3474 M3244 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,0],[0,1,0,0,0,1],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n3244
#print axioms n2270
end Sun34.PaperC.Five
