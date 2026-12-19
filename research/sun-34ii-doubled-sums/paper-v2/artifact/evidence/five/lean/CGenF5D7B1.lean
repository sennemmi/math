import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3284 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,2,0)]
theorem n3284 : R M3284 G := by
  apply branch u v required M3284 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M3232) (by rfl) n3232
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M3170) (by rfl) n3170
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M3259) (by rfl) n3259
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M3282) (by rfl) n3282
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,1],[0,0,0,1,0],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M3283) (by rfl) n3283
def M3287 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n3287 : R M3287 G := by
  exact symmetry u v required M3287 M2941 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n2941
def M3318 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,-2,2,-2)]
theorem n3318 : R M3318 G := by
  apply branch u v required M3318 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[1,-1,1,0,0,1],[1,-1,1,0,0,0]] (target:=M3291) (by rfl) n3291
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M3301) (by rfl) n3301
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[1,0,0,-1,1,-1]] (target:=M3317) (by rfl) n3317
def M3353 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,0,-2)]
theorem n3353 : R M3353 G := by
  exact symmetry u v required M3353 M2985 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n2985
def M3418 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,0,0,-2)]
theorem n3418 : R M3418 G := by
  exact symmetry u v required M3418 M942 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n942
def M3433 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,6,-8,2)]
theorem n3433 : R M3433 G := by
  apply branch u v required M3433 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,0,2,0,0,1,-1],[1,0,1,0,0,0,0],[3,0,3,0,0,0,-1]] (target:=M3431) (by rfl) n3431
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0],[-1,0,2,-1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,-1],[-2,0,2,-2,0,0,-1],[-3,0,3,-3,0,0,-2]] (target:=M3432) (by rfl) n3432
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M3444 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,2,-6,0),(0,0,0,0,0,4,-2,-2)]
theorem n3444 : R M3444 G := by
  apply branch u v required M3444 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,3,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,1,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[2,0,1,-2,2,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-1,1],[4,0,0,-4,4,-2,1]] (target:=M3432) (by rfl) n3432
def M3449 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,0,-2)]
theorem n3449 : R M3449 G := by
  apply branch u v required M3449 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,1,1],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,1]] (target:=M3431) (by rfl) n3431
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,1],[0,0,0,0,0,0,1],[-1,1,0,-1,0,-1,1]] (target:=M3448) (by rfl) n3448
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1],[1,0,0,-1,1,-1,0]] (target:=M3431) (by rfl) n3431
def M3460 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-2,-2)]
theorem n3460 : R M3460 G := by
  apply branch u v required M3460 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-5,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[-1,1,1,-1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,-1,1],[-2,2,0,-2,0,-2,1]] (target:=M3459) (by rfl) n3459
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,-1],[1,0,1,-1,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[1,0,0,-1,1,-1,1],[2,0,0,-2,2,-2,1]] (target:=M3432) (by rfl) n3432
def M3481 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,6,-6,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-6,0),(0,0,0,0,0,8,-10,2)]
theorem n3481 : R M3481 G := by
  apply branch u v required M3481 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,-1],[-3,3,0,0,-3,0,-1],[-2,2,0,0,-2,0,-1]] (target:=M3479) (by rfl) n3479
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,2,-3],[-1,0,2,0,-1,1,-2],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,0,-2,3,-3],[-1,0,1,0,-1,1,-1],[-4,0,4,0,-4,4,-5]] (target:=M3480) (by rfl) n3480
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M3500 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4)]
theorem n3500 : R M3500 G := by
  apply branch u v required M3500 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M3486) (by rfl) n3486
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1],[1,-1,1,0,1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,1]] (target:=M3491) (by rfl) n3491
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,0]] (target:=M3499) (by rfl) n3499
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,-1,1,1]] (target:=M3486) (by rfl) n3486
def M3510 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2)]
theorem n3510 : R M3510 G := by
  apply branch u v required M3510 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,-1]] (target:=M3505) (by rfl) n3505
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,0]] (target:=M3508) (by rfl) n3508
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M3563 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,0,2,-4,0)]
theorem n3563 : R M3563 G := by
  apply branch u v required M3563 false P107
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,-1,0,0,1,0],[0,0,0,0,0,1],[1,1,0,0,0,0]] (target:=M3549) (by rfl) n3549
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M3550) (by rfl) n3550
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3558) (by rfl) n3558
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1],[-1,0,1,1,-1,1],[0,0,0,1,0,0],[-1,0,0,1,0,1],[1,0,0,-1,1,-1],[0,0,0,0,0,1]] (target:=M3550) (by rfl) n3550
def M3596 : List V := [(1,0,0,0,0,-4,4,0),(0,1,0,0,0,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-4,2,2),(0,0,0,0,2,4,-4,0)]
theorem n3596 : R M3596 G := by
  apply branch u v required M3596 false P55
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,0],[1,0,1,1,0,0],[0,0,0,1,0,0],[2,0,0,2,1,0],[-2,0,0,-2,0,1],[1,0,0,1,0,0]] (target:=M3577) (by rfl) n3577
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0],[-1,0,2,0,-1,0],[0,0,0,1,0,0],[-2,0,2,0,-1,0],[2,0,-2,0,2,1],[-1,0,1,0,-1,0]] (target:=M3577) (by rfl) n3577
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,1],[-1,0,0,1,-1,0]] (target:=M3595) (by rfl) n3595
def M3618 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,0,2,0,0)]
theorem n3618 : R M3618 G := by
  apply branch u v required M3618 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,-1],[1,-1,2,0,0,-1],[0,0,0,1,0,0],[1,-1,1,0,1,-1],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M3608) (by rfl) n3608
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,1],[0,0,0,1,0,0],[-1,1,0,0,0,1],[0,0,0,0,0,1],[-1,1,0,0,-1,1]] (target:=M3610) (by rfl) n3610
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M3610) (by rfl) n3610
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M3617) (by rfl) n3617
def M3790 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,0,4,-4,0)]
theorem n3790 : R M3790 G := by
  apply branch u v required M3790 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,1,0],[-1,0,0,0,0],[2,0,0,2,1],[1,0,0,1,0]] (target:=M3661) (by rfl) n3661
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,-1],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M3675) (by rfl) n3675
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[2,0,-2,2,1]] (target:=M3747) (by rfl) n3747
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M3783) (by rfl) n3783
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M3789) (by rfl) n3789
def M3948 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,4,2,-4,-2)]
theorem n3948 : R M3948 G := by
  apply branch u v required M3948 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,0,-1],[0,0,0,1,0,0],[-1,-1,0,0,1,1],[1,1,0,0,0,0],[-1,-1,0,0,0,1]] (target:=M3932) (by rfl) n3932
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-2,0,0,0,-1,1],[-1,0,0,0,-1,1],[-2,0,0,0,-2,1]] (target:=M3944) (by rfl) n3944
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M3981 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,0,-2)]
theorem n3981 : R M3981 G := by
  exact symmetry u v required M3981 M1177 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n1177
def M4198 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4198 : R M4198 G := by
  apply branch u v required M4198 false P20
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[1,1,0,0,0],[2,2,0,-1,1],[2,2,0,-1,0]] (target:=M4077) (by rfl) n4077
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4091) (by rfl) n4091
  · exact castRows u v required _ [[0,1,0,0,0],[1,-1,2,1,0],[-2,2,-2,-1,0],[-1,1,-1,-1,1],[-1,1,-1,-1,0]] (target:=M4194) (by rfl) n4194
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4195) (by rfl) n4195
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M4362 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n4362 : R M4362 G := by
  apply branch u v required M4362 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4289) (by rfl) n4289
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4317) (by rfl) n4317
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4338) (by rfl) n4338
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4345) (by rfl) n4345
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M4361) (by rfl) n4361
def M4388 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2)]
theorem n4388 : R M4388 G := by
  apply branch u v required M4388 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M4378) (by rfl) n4378
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,1]] (target:=M4387) (by rfl) n4387
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M4517 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,-4,0,0)]
theorem n4517 : R M4517 G := by
  apply branch u v required M4517 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M4420) (by rfl) n4420
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[-1,1,1,-1,-1],[0,0,0,1,0],[1,-1,0,1,1],[2,-2,0,2,1]] (target:=M4433) (by rfl) n4433
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[2,0,-2,2,1],[1,0,-1,1,0]] (target:=M4469) (by rfl) n4469
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M4496) (by rfl) n4496
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M4516) (by rfl) n4516
def M4557 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n4557 : R M4557 G := by
  apply branch u v required M4557 false P80
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1],[-1,0,0,0,0,1],[0,0,0,1,0,0],[1,0,1,0,1,-1],[-1,0,-1,0,0,1],[0,0,0,0,0,1]] (target:=M4537) (by rfl) n4537
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M4551) (by rfl) n4551
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
def M4611 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,-4,2)]
theorem n4611 : R M4611 G := by
  apply branch u v required M4611 false P80
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,1],[1,0,0,1,0,0]] (target:=M4599) (by rfl) n4599
  · exact castRows u v required _ [[1,1,0,0,1,-1],[1,0,1,0,1,-1],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-2,0,0,0,-2,1]] (target:=M4608) (by rfl) n4608
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
def M4678 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-2,0)]
theorem n4678 : R M4678 G := by
  apply branch u v required M4678 false P58
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,-1],[0,0,0,1,0,0],[2,0,0,2,1,-2],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M4665) (by rfl) n4665
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4677) (by rfl) n4677
def M4716 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,6,-2),(0,0,0,0,0,2,-2,0)]
theorem n4716 : R M4716 G := by
  apply branch u v required M4716 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,1],[0,0,0,1,0,0],[-1,1,0,0,0,1],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M4707) (by rfl) n4707
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[1,0,-1,1,0,0],[0,0,0,0,0,1]] (target:=M4715) (by rfl) n4715
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M4751 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,0,-4,0)]
theorem n4751 : R M4751 G := by
  apply branch u v required M4751 false P78
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M4730) (by rfl) n4730
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,0]] (target:=M4741) (by rfl) n4741
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,-1,1,0]] (target:=M4750) (by rfl) n4750
def M4810 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,-2,0)]
theorem n4810 : R M4810 G := by
  apply branch u v required M4810 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,4,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,1,0],[1,-1,0,0,1,1,-1]] (target:=M4809) (by rfl) n4809
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,0] (by decide +kernel) (by rfl)
def M4839 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,-2,2,0)]
theorem n4839 : R M4839 G := by
  apply branch u v required M4839 false P104
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,1,0]] (target:=M4830) (by rfl) n4830
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,1],[1,0,-1,0,1,0]] (target:=M4837) (by rfl) n4837
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4905 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-4,0,2),(0,0,0,0,4,-4,-2,0)]
theorem n4905 : R M4905 G := by
  apply branch u v required M4905 false P67
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1],[1,1,1,0,0,-1],[0,0,0,1,0,0],[1,1,0,0,1,-1],[1,1,0,0,0,0],[2,2,0,0,0,-1]] (target:=M4890) (by rfl) n4890
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[-1,1,1,0,-1,-1],[0,0,0,1,0,0],[-1,1,0,0,0,-1],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M4902) (by rfl) n4902
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1],[-1,0,2,0,-1,-1],[0,0,0,1,0,0],[-1,0,1,0,0,-1],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M4890) (by rfl) n4890
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M4922 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,0,0)]
theorem n4922 : R M4922 G := by
  apply branch u v required M4922 false P23
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,0],[0,0,0,0,0,1]] (target:=M4909) (by rfl) n4909
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M4914) (by rfl) n4914
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[1,0,0,1,0,1],[0,0,0,1,0,0],[1,0,-1,1,1,1],[1,0,-1,1,0,1],[0,0,0,0,0,1]] (target:=M4921) (by rfl) n4921
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,1],[0,0,0,1,0,0],[-1,0,0,1,0,1],[-1,0,0,1,-1,1],[0,0,0,0,0,1]] (target:=M4909) (by rfl) n4909
def M4943 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4943 : R M4943 G := by
  apply branch u v required M4943 false P83
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,0,1],[0,0,0,1,0,0],[-1,0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4940) (by rfl) n4940
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M4961 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4961 : R M4961 G := by
  apply branch u v required M4961 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[2,0,-1,2,0,0],[0,0,0,1,0,0],[2,0,-2,2,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M4958) (by rfl) n4958
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[-2,0,3,0,-2,0],[0,0,0,1,0,0],[-2,0,2,0,-1,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M4959) (by rfl) n4959
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M4964 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,8,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n4964 : R M4964 G := by
  exact symmetry u v required M4964 M4809 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-1,4],[0,0,0,1,0,-1,3],[0,0,1,0,0,0,1],[0,1,0,0,0,-1,2],[0,0,0,0,1,-1,1],[0,0,0,0,0,-1,4],[0,0,0,0,0,-1,5]] (by rfl) n4809
def M4987 : List V := [(1,0,0,0,0,0,10,-8),(0,1,0,0,0,0,14,-12),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,10,-12),(0,0,0,0,0,2,14,-16),(0,0,0,0,0,0,20,-20)]
theorem n4987 : R M4987 G := by
  apply branch u v required M4987 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,-5,-1,0,6,6,-6,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,0,-1],[-1,0,2,-1,0,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,1,0,-1],[-1,0,1,-1,0,0,1,-1],[1,0,-1,1,0,0,0,1]] (target:=M4986) (by rfl) n4986
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,5,0,-6,-6,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M5006 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,-4,0,2),(0,0,0,0,6,-4,-2,0)]
theorem n5006 : R M5006 G := by
  apply branch u v required M5006 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,2,0,0,-1],[0,0,0,1,0,0],[2,0,2,0,1,-2],[2,0,2,0,0,-1],[1,0,1,0,0,-1]] (target:=M4999) (by rfl) n4999
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,0,-1,0],[0,0,0,1,0,0],[-2,0,2,0,-1,0],[-2,0,2,0,-2,1],[-1,0,1,0,-1,0]] (target:=M5005) (by rfl) n5005
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1] (by decide +kernel) (by rfl)
def M5010 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n5010 : R M5010 G := by
  apply branch u v required M5010 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,0,1],[-1,1,0,-1,-1,1],[0,0,0,0,0,1]] (target:=M5009) (by rfl) n5009
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,0,1],[0,0,0,1,0,0],[-1,1,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4959) (by rfl) n4959
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,1,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4967) (by rfl) n4967
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,1,0],[-1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M5009) (by rfl) n5009
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
def M5057 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,-2,-2,2)]
theorem n5057 : R M5057 G := by
  apply branch u v required M5057 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M3172) (by rfl) n3172
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M5056) (by rfl) n5056
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[0,0,1,0,0,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M4967) (by rfl) n4967
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M5064 : List V := [(1,0,0,0,0,-2,2,2),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,2,-2,-2)]
theorem n5064 : R M5064 G := by
  exact symmetry u v required M5064 M5046 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n5046
def M5093 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-6,4)]
theorem n5093 : R M5093 G := by
  apply branch u v required M5093 false P81
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M5087) (by rfl) n5087
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0],[2,0,-1,0,2,0],[0,0,0,1,0,0],[1,0,-1,0,2,0],[-2,0,2,0,-2,1],[1,0,-1,0,1,0]] (target:=M5092) (by rfl) n5092
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0] (by decide +kernel) (by rfl)
def M5107 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,6,-10),(0,0,0,0,0,0,10,-10)]
theorem n5107 : R M5107 G := by
  apply branch u v required M5107 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,0,2,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [7,1,6,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-3,1,0,-4,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-6,1,0,-1,-6,-6,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [3,-2,3,-1,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,-1,1,0,1,1,-1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,1,0,0,-1,-1,1,0],[0,0,0,0,0,0,0,1]] (target:=M4809) (by rfl) n4809
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-19,1,18,-19,0,0,-9,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [6,1,0,-7,6,6,0,-3] (by decide +kernel) (by rfl)
def M5112 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2)]
theorem n5112 : R M5112 G := by
  exact symmetry u v required M5112 M1373 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n1373
def M5164 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n5164 : R M5164 G := by
  exact symmetry u v required M5164 M4194 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1],[0,0,0,1,0]] (by rfl) n4194
def M5213 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,-1,0,2,0,-2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n5213 : R M5213 G := by
  apply branch u v required M5213 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,0,1],[-2,2,-2,0,-1,2],[0,0,0,0,0,1]] (target:=M5209) (by rfl) n5209
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5211) (by rfl) n5211
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
def M5254 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-2,-4)]
theorem n5254 : R M5254 G := by
  apply branch u v required M5254 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[1,0,1,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M5193) (by rfl) n5193
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5245) (by rfl) n5245
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5253) (by rfl) n5253
def M5321 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,0,-2)]
theorem n5321 : R M5321 G := by
  apply branch u v required M5321 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5268) (by rfl) n5268
  · exact castRows u v required _ [[1,1,0,1,-1,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[1,0,0,1,0,0],[0,0,0,0,0,1],[2,0,0,2,-1,0]] (target:=M5285) (by rfl) n5285
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5294) (by rfl) n5294
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,0]] (target:=M5318) (by rfl) n5318
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M5371 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,0,-2)]
theorem n5371 : R M5371 G := by
  apply branch u v required M5371 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,-1,1],[0,0,1,0,0,0],[-1,0,0,0,0,-1],[1,0,0,1,0,1],[0,0,0,0,0,1],[2,0,0,2,-1,2]] (target:=M5328) (by rfl) n5328
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5340) (by rfl) n5340
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,1],[0,0,0,0,0,1],[1,-1,0,1,0,1]] (target:=M5360) (by rfl) n5360
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5369) (by rfl) n5369
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M5417 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-2,-2,0)]
theorem n5417 : R M5417 G := by
  apply branch u v required M5417 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M5406) (by rfl) n5406
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M5406) (by rfl) n5406
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[0,0,1,0,0,0],[-1,1,0,1,-1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M5415) (by rfl) n5415
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
#print axioms n3284
end Sun34.PaperC.Five
