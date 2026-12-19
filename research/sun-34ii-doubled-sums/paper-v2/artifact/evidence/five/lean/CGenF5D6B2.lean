import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3480 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n3480 : R M3480 G := by
  exact symmetry u v required M3480 M2954 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-2,0],[0,0,1,0,0,0,0],[0,0,0,1,0,1,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-3,0],[0,0,0,0,0,-5,1],[0,0,0,0,0,-1,0]] (by rfl) n2954
def M3486 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n3486 : R M3486 G := by
  exact symmetry u v required M3486 M3230 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,2],[0,0,1,0,0,0],[0,0,0,1,0,1],[0,1,0,0,0,3],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n3230
def M3501 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-4,0)]
theorem n3501 : R M3501 G := by
  exact symmetry u v required M3501 M3077 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n3077
def M3505 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,4,-6)]
theorem n3505 : R M3505 G := by
  exact symmetry u v required M3505 M3364 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-1],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n3364
def M3508 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,2,-6)]
theorem n3508 : R M3508 G := by
  apply branch u v required M3508 false P22
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,0,-3,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,1,1],[-1,1,-1,0,0,0,1],[-2,2,-2,0,0,0,1]] (target:=M958) (by rfl) n958
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,0,1],[-1,1,0,-1,0,-1,0]] (target:=M3507) (by rfl) n3507
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M3540 : List V := [(1,0,0,0,0,-2,0,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,-2,2),(0,0,0,0,2,2,0,0)]
theorem n3540 : R M3540 G := by
  apply branch u v required M3540 false P55
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M3527) (by rfl) n3527
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M3527) (by rfl) n3527
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,1],[-1,0,0,1,-1,0]] (target:=M3539) (by rfl) n3539
def M3550 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,-4,0)]
theorem n3550 : R M3550 G := by
  exact symmetry u v required M3550 M3527 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n3527
def M3577 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,-8,4),(0,0,0,0,0,2,2,-2)]
theorem n3577 : R M3577 G := by
  apply branch u v required M3577 false P79
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,1],[0,0,0,0,0,0,1],[1,0,0,0,1,0,1]] (target:=M3574) (by rfl) n3574
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M3608 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0)]
theorem n3608 : R M3608 G := by
  apply branch u v required M3608 false P13
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,-1],[-1,0,1,1,-1,0,-1],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,-1]] (target:=M3607) (by rfl) n3607
def M3610 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n3610 : R M3610 G := by
  exact symmetry u v required M3610 M3549 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,0,0,-1],[0,0,0,0,1,0]] (by rfl) n3549
def M3747 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3747 : R M3747 G := by
  apply branch u v required M3747 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3704) (by rfl) n3704
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3733) (by rfl) n3733
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3746) (by rfl) n3746
def M3872 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,-2,0)]
theorem n3872 : R M3872 G := by
  apply branch u v required M3872 false P30
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,1],[0,0,0,1,0,0],[-1,0,-1,0,1,1],[0,0,0,0,0,1],[1,0,1,0,0,-1]] (target:=M3849) (by rfl) n3849
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M3861) (by rfl) n3861
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[1,-1,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M3871) (by rfl) n3871
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M3912 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,4,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,2,0)]
theorem n3912 : R M3912 G := by
  apply branch u v required M3912 false P99
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,1,1]] (target:=M3894) (by rfl) n3894
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1],[2,0,-1,0,2,2],[0,0,0,1,0,0],[1,0,-1,0,2,1],[-1,0,1,0,-1,0],[-1,0,1,0,-1,-1]] (target:=M3911) (by rfl) n3911
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,1] (by decide +kernel) (by rfl)
def M3944 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,4,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-6,0),(0,0,0,0,2,4,-6,-2),(0,0,0,0,0,6,-8,-2)]
theorem n3944 : R M3944 G := by
  apply branch u v required M3944 false P74
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,-1],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,0,-1],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[3,3,0,0,0,0,-1]] (target:=M3937) (by rfl) n3937
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,1,-1],[2,0,1,2,0,2,-2],[0,0,0,1,0,0,0],[2,0,0,2,1,2,-2],[2,0,0,2,0,3,-2],[2,0,0,2,0,2,-1],[3,0,0,3,0,3,-2]] (target:=M3939) (by rfl) n3939
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M4076 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0)]
theorem n4076 : R M4076 G := by
  apply branch u v required M4076 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[-2,0,-2,0,1]] (target:=M4032) (by rfl) n4032
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[2,-2,2,0,1],[1,-1,1,0,0]] (target:=M4047) (by rfl) n4047
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,1],[0,0,0,1,0],[0,0,0,0,1],[1,0,-1,1,1]] (target:=M4068) (by rfl) n4068
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M4074) (by rfl) n4074
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,-1] (by decide +kernel) (by rfl)
def M4194 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4194 : R M4194 G := by
  apply branch u v required M4194 false P56
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,1,1,-1,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[1,0,1,0,-1,0]] (target:=M4140) (by rfl) n4140
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4191) (by rfl) n4191
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4193) (by rfl) n4193
def M4253 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,-4,0)]
theorem n4253 : R M4253 G := by
  apply branch u v required M4253 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M4217) (by rfl) n4217
  · exact castRows u v required _ [[-1,1,0,-1,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[-2,0,0,-2,1]] (target:=M880) (by rfl) n880
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (target:=M880) (by rfl) n880
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M4217) (by rfl) n4217
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4239) (by rfl) n4239
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M4252) (by rfl) n4252
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M4287 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0)]
theorem n4287 : R M4287 G := by
  apply branch u v required M4287 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,-1,0]] (target:=M4266) (by rfl) n4266
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,-1],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,0],[-2,2,0,-2,-1]] (target:=M4273) (by rfl) n4273
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,0],[0,0,0,0,1]] (target:=M4239) (by rfl) n4239
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M4286) (by rfl) n4286
def M4289 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n4289 : R M4289 G := by
  exact symmetry u v required M4289 M3077 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n3077
def M4317 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n4317 : R M4317 G := by
  apply branch u v required M4317 false P9
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M4307) (by rfl) n4307
  · exact castRows u v required _ [[1,0,0,1,0,0],[-1,1,1,-1,0,-1],[0,0,0,1,0,0],[1,-1,0,1,1,0],[1,-1,0,1,0,1],[2,-2,0,2,0,1]] (target:=M4313) (by rfl) n4313
  · exact castRows u v required _ [[1,0,0,0,1,0],[-1,1,1,0,-1,-1],[0,0,0,1,0,0],[1,-1,0,0,2,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M4315) (by rfl) n4315
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[1,0,0,1,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M4315) (by rfl) n4315
  · exact castRows u v required _ [[-1,1,1,0,-1,-1],[1,0,0,0,1,0],[0,0,0,1,0,0],[-1,0,1,0,0,-1],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M4313) (by rfl) n4313
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M4316) (by rfl) n4316
def M4338 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n4338 : R M4338 G := by
  apply branch u v required M4338 false P20
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M4328) (by rfl) n4328
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-2,0,2,0,-2,1]] (target:=M4337) (by rfl) n4337
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M4345 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n4345 : R M4345 G := by
  apply branch u v required M4345 false P20
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-2,2,-1,0,0,-1],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M4344) (by rfl) n4344
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M4328) (by rfl) n4328
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M4361 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4361 : R M4361 G := by
  apply branch u v required M4361 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,1],[-2,0,0,-2,1,1],[0,0,0,0,0,1]] (target:=M4350) (by rfl) n4350
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,2,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M4352) (by rfl) n4352
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4357) (by rfl) n4357
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,1,0],[-2,0,2,-2,1,0],[0,0,0,0,0,1]] (target:=M4360) (by rfl) n4360
def M4378 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,-10,6)]
theorem n4378 : R M4378 G := by
  apply branch u v required M4378 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,0,-2,-1,-1],[-1,0,1,0,-1,-1,0],[-2,0,2,0,-2,-2,-1]] (target:=M4376) (by rfl) n4376
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,2,-2,-2,1],[-1,0,0,1,-1,-1,0]] (target:=M4377) (by rfl) n4377
def M4403 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4)]
theorem n4403 : R M4403 G := by
  apply branch u v required M4403 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M4393) (by rfl) n4393
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M4394) (by rfl) n4394
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,1]] (target:=M4402) (by rfl) n4402
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M4420 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4420 : R M4420 G := by
  apply branch u v required M4420 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4412) (by rfl) n4412
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,-1,1],[0,0,0,1,0,0],[-1,1,0,-1,0,1],[-1,1,0,-1,-1,1],[0,0,0,0,0,1]] (target:=M4413) (by rfl) n4413
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4417) (by rfl) n4417
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M4469 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n4469 : R M4469 G := by
  apply branch u v required M4469 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M3733) (by rfl) n3733
  · exact castRows u v required _ [[1,0,0,1,0,0],[1,-1,1,1,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,0],[0,0,0,0,0,1],[2,-2,0,2,1,0]] (target:=M4456) (by rfl) n4456
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4465) (by rfl) n4465
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4537 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,6),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4537 : R M4537 G := by
  apply branch u v required M4537 false P88
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,-1,0],[0,0,0,0,0,0,1]] (target:=M4533) (by rfl) n4533
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,1,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,-1,0],[0,0,0,0,0,1,0],[-1,0,0,1,-1,-1,0],[0,0,0,0,0,0,1]] (target:=M4536) (by rfl) n4536
def M4608 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,2,0,-6,2),(0,0,0,0,0,2,-8,2)]
theorem n4608 : R M4608 G := by
  apply branch u v required M4608 false P34
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[1,0,1,0,0,-1,0]] (target:=M4601) (by rfl) n4601
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M4604) (by rfl) n4604
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4650 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4650 : R M4650 G := by
  apply branch u v required M4650 false P57
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4628) (by rfl) n4628
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4639) (by rfl) n4639
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4649) (by rfl) n4649
def M4677 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-2,0)]
theorem n4677 : R M4677 G := by
  apply branch u v required M4677 false P52
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1],[1,1,1,0,0,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,-1],[2,2,0,0,0,-1,-1],[2,2,0,0,0,-1,-2]] (target:=M4672) (by rfl) n4672
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,1,0],[-2,2,0,-2,0,-1,0],[-1,1,0,-1,0,-1,1],[-1,1,0,-1,0,-1,0]] (target:=M4675) (by rfl) n4675
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M4697 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4697 : R M4697 G := by
  apply branch u v required M4697 false P56
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,1,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[1,0,0,1,-1,0]] (target:=M4682) (by rfl) n4682
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4696) (by rfl) n4696
def M4715 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-2,0)]
theorem n4715 : R M4715 G := by
  apply branch u v required M4715 false P55
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,-1,0,1,0,1],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M4711) (by rfl) n4711
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0] (by decide +kernel) (by rfl)
def M4750 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,4,-6,0)]
theorem n4750 : R M4750 G := by
  apply branch u v required M4750 false P60
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,0,-1],[2,2,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M4748) (by rfl) n4748
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,-4,-2] (by decide +kernel) (by rfl)
def M4809 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,8,-10),(0,0,0,0,0,0,10,-10)]
theorem n4809 : R M4809 G := by
  apply branch u v required M4809 false P51
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,-2,0],[1,1,1,0,0,0,-1,0],[0,0,0,1,0,0,0,0],[1,1,0,0,1,0,-1,0],[1,1,0,0,0,1,-1,0],[3,3,0,0,0,0,-2,0],[3,3,0,0,0,0,-3,1],[1,1,0,0,0,0,-1,0]] (target:=M4804) (by rfl) n4804
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,0,-1] (by decide +kernel) (by rfl)
def M4837 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,2)]
theorem n4837 : R M4837 G := by
  apply branch u v required M4837 false P110
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,0],[-2,0,-1,0,0,-2,0],[-1,0,-1,1,0,-1,0],[-1,0,-1,0,1,-1,0],[1,0,1,0,0,2,0],[2,0,2,0,0,2,1],[1,0,1,0,0,1,0]] (target:=M4834) (by rfl) n4834
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,2,-1],[1,-1,1,0,0,1,0],[1,-1,1,0,0,1,-1]] (target:=M4836) (by rfl) n4836
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4867 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,2,2),(0,0,0,0,4,-2,0,0)]
theorem n4867 : R M4867 G := by
  apply branch u v required M4867 false P111
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M4850) (by rfl) n4850
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[1,0,0,1,0,0]] (target:=M4857) (by rfl) n4857
  · exact castRows u v required _ [[1,1,0,0,1,-1],[1,0,1,0,1,-1],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-2,0,0,0,-2,1]] (target:=M4862) (by rfl) n4862
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M4850) (by rfl) n4850
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4880 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,2,0)]
theorem n4880 : R M4880 G := by
  apply branch u v required M4880 false P67
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,1],[0,0,0,1,0,0],[-1,0,0,0,0,1],[-1,0,0,0,-1,1],[0,0,0,0,0,1]] (target:=M4870) (by rfl) n4870
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,0],[0,0,0,0,0,1]] (target:=M4870) (by rfl) n4870
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M4877) (by rfl) n4877
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M4890 : List V := [(1,0,0,0,0,6,2,-2),(0,1,0,0,0,4,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,8,2,-4)]
theorem n4890 : R M4890 G := by
  apply branch u v required M4890 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,0,3,-3,0],[2,0,1,0,2,-2,0],[0,0,0,1,0,0,0],[1,0,0,0,2,-1,0],[1,0,0,0,1,0,0],[3,0,0,0,3,-3,1],[4,0,0,0,4,-4,1]] (target:=M4887) (by rfl) n4887
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M4909 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,0)]
theorem n4909 : R M4909 G := by
  exact symmetry u v required M4909 M4857 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n4857
def M4921 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0)]
theorem n4921 : R M4921 G := by
  apply branch u v required M4921 false P22
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,1]] (target:=M4919) (by rfl) n4919
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
def M4940 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4940 : R M4940 G := by
  apply branch u v required M4940 false P39
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,1,-1],[0,0,0,0,0,0,1]] (target:=M4935) (by rfl) n4935
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[1,0,2,0,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[-1,0,-1,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4938) (by rfl) n4938
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4958 : List V := [(1,0,0,0,0,-4,0,6),(0,1,0,0,0,-6,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-8,0,10),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n4958 : R M4958 G := by
  apply branch u v required M4958 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M4951) (by rfl) n4951
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[0,0,0,0,0,1,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,0,1]] (target:=M4951) (by rfl) n4951
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,0],[-1,0,1,1,-1,1,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,1,0],[0,0,0,0,0,1,0],[-1,0,0,1,-1,1,0],[0,0,0,0,0,0,1]] (target:=M4957) (by rfl) n4957
def M4959 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4959 : R M4959 G := by
  exact symmetry u v required M4959 M1320 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,-2],[0,0,0,1,0,-1],[0,0,1,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n1320
def M4967 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4967 : R M4967 G := by
  exact symmetry u v required M4967 M1372 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,2],[0,0,0,1,0,3],[0,0,1,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n1372
def M4986 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n4986 : R M4986 G := by
  exact symmetry u v required M4986 M1129 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,2,-1],[0,0,0,1,0,4,-3],[0,1,0,0,0,3,-2],[0,0,1,0,0,0,0],[0,0,0,0,1,3,-2],[0,0,0,0,0,3,-2],[0,0,0,0,0,5,-3]] (by rfl) n1129
def M4999 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,4,2),(0,0,0,0,6,0,2,0),(0,0,0,0,0,2,2,0)]
theorem n4999 : R M4999 G := by
  apply branch u v required M4999 false P48
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,-1,0],[1,-1,1,0,1,-1,0],[0,0,0,1,0,0,0],[1,-1,0,0,2,-1,0],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1],[3,-3,0,0,3,-1,0]] (target:=M4998) (by rfl) n4998
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
def M5005 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,0,2),(0,0,0,0,6,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n5005 : R M5005 G := by
  apply branch u v required M5005 false P99
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-2,0,1,0,-2,0,0],[-3,0,0,1,-3,1,0],[-2,0,0,0,-1,0,0],[1,0,0,0,1,0,0],[0,0,0,0,0,0,1],[3,0,0,0,3,-1,0]] (target:=M5003) (by rfl) n5003
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
#print axioms n3480
end Sun34.PaperC.Five
