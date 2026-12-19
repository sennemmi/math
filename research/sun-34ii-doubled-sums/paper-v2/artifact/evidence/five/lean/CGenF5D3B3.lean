import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3494 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n3494 : R M3494 G := by
  apply branch u v required M3494 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,0,1,-1,0,1,0],[1,0,0,1,1,-1,0,1,0],[0,0,0,0,1,0,0,0,0],[1,0,0,0,1,0,0,1,0],[1,0,0,0,1,-1,1,1,0],[0,0,0,0,0,0,0,1,0],[-1,0,0,0,-1,1,0,-1,0]] (target:=M932) (by rfl) n932
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,1,1,-1,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[-1,1,0,-1,0,1,0,0,0],[-1,1,0,-1,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,0,0,0]] (target:=M932) (by rfl) n932
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,-2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,0,0,-4,-2] (by decide +kernel) (by rfl)
def M3525 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n3525 : R M3525 G := by
  exact symmetry u v required M3525 M987 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,2,-1],[0,0,0,1,0,0,3,-2],[0,1,0,0,0,0,4,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n987
def M3536 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3536 : R M3536 G := by
  exact symmetry u v required M3536 M1349 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-4,0,3,0],[-1,0,0,1,-3,0,2,0],[-1,1,0,0,-2,0,1,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-3,1,1,0],[0,0,0,0,-5,0,3,0]] (by rfl) n1349
def M3644 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,2,0,-8),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3644 : R M3644 G := by
  apply branch u v required M3644 false P86
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,2,0,0,0,-1,-1],[0,0,0,1,0,0,0,0],[2,0,2,0,1,0,-1,-2],[3,0,3,0,0,1,-2,-3],[1,0,1,0,0,0,0,-1],[2,0,2,0,0,0,-1,-1],[2,0,2,0,0,0,-1,-2]] (target:=M3638) (by rfl) n3638
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,1,0,0,0,-1],[0,0,0,1,0,0,0,0],[1,0,0,1,1,0,0,-1],[2,0,0,2,0,1,0,-2],[1,0,0,1,0,0,1,-1],[1,0,0,1,0,0,0,0],[1,0,0,1,0,0,0,-1]] (target:=M3642) (by rfl) n3642
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-4,0,0,-1,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,0],[2,0,-2,2,1,0,1,0],[3,0,-3,3,0,1,1,0],[1,0,-1,1,0,0,1,0],[2,0,-2,2,0,0,1,1],[2,0,-2,2,0,0,1,0]] (target:=M3638) (by rfl) n3638
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M3658 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,2,0,-4),(0,0,0,0,6,0,0,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3658 : R M3658 G := by
  apply branch u v required M3658 false P26
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,0],[1,1,1,0,0,-1,0,0],[0,0,0,1,0,0,0,0],[2,2,0,0,1,-2,0,0],[2,2,0,0,0,-1,0,0],[3,3,0,0,0,-2,1,0],[3,3,0,0,0,-2,0,1],[3,3,0,0,0,-2,0,0]] (target:=M3655) (by rfl) n3655
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,0,1,-1,-1,0],[0,0,0,1,0,0,0,0],[1,0,0,0,2,-1,-1,0],[4,0,0,0,4,-3,-2,0],[1,0,0,0,1,-1,0,0],[2,0,0,0,2,-2,-1,1],[2,0,0,0,2,-2,-1,0]] (target:=M3657) (by rfl) n3657
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,-1],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,0,-1],[-4,4,-4,0,0,1,2,-4],[-1,1,-1,0,0,0,1,-1],[-2,2,-2,0,0,0,1,-1],[-2,2,-2,0,0,0,1,-2]] (target:=M3657) (by rfl) n3657
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,-1,0] (by decide +kernel) (by rfl)
def M3675 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-4,0)]
theorem n3675 : R M3675 G := by
  apply branch u v required M3675 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3671) (by rfl) n3671
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M3720 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n3720 : R M3720 G := by
  exact symmetry u v required M3720 M682 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,0,0,1],[-1,1,0,-1,0,0,1],[-1,0,1,0,0,0,0],[0,0,0,-1,0,0,1],[0,0,0,-1,1,0,1],[0,0,0,-1,0,0,2],[0,0,0,-1,0,1,0]] (by rfl) n682
def M3765 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-4,0)]
theorem n3765 : R M3765 G := by
  apply branch u v required M3765 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[0,0,0,0,0,0,1],[1,1,0,0,0,-1,0]] (target:=M3758) (by rfl) n3758
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,1],[0,0,0,0,1,0,0],[-1,0,-1,0,0,2,-1],[-2,0,-2,0,0,2,-1],[-1,0,-1,0,0,1,-1]] (target:=M3761) (by rfl) n3761
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,0],[0,0,0,0,1,0,0],[1,-1,0,0,1,1,0],[2,-2,0,0,2,0,1],[1,-1,0,0,1,0,0]] (target:=M3761) (by rfl) n3761
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,-1],[1,0,-1,0,1,0,0],[1,0,-1,0,1,0,-1]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,-1] (by decide +kernel) (by rfl)
def M3768 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3768 : R M3768 G := by
  apply branch u v required M3768 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3634) (by rfl) n3634
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
def M3769 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n3769 : R M3769 G := by
  exact symmetry u v required M3769 M1111 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,0],[0,0,0,1,0,1,-1],[0,1,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,1,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,2,-1]] (by rfl) n1111
def M3771 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3771 : R M3771 G := by
  exact symmetry u v required M3771 M3274 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,1,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-3,0],[0,0,0,0,0,-2,1],[0,0,0,0,0,-1,0]] (by rfl) n3274
def M3780 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3780 : R M3780 G := by
  exact symmetry u v required M3780 M2850 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,1,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-2,0],[0,0,0,0,0,-2,1],[0,0,0,0,0,-1,0]] (by rfl) n2850
def M3809 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0)]
theorem n3809 : R M3809 G := by
  apply branch u v required M3809 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,1]] (target:=M3800) (by rfl) n3800
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,1,0]] (target:=M3808) (by rfl) n3808
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M3834 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n3834 : R M3834 G := by
  apply branch u v required M3834 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[-2,0,-1,0,0,2,-1],[0,0,0,1,0,0,0],[-1,0,-1,0,1,1,-1],[-1,0,-1,0,0,2,-1],[-1,0,-1,0,0,1,0],[-2,0,-2,0,0,2,-1]] (target:=M3824) (by rfl) n3824
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,0]] (target:=M3833) (by rfl) n3833
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,0,1],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-2,0,0,2,-2,0,1]] (target:=M3824) (by rfl) n3824
def M3847 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3847 : R M3847 G := by
  exact symmetry u v required M3847 M563 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-4,0,3,0],[-1,0,0,1,-2,0,1,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-2,1,1,0],[0,0,0,0,-5,0,3,0]] (by rfl) n563
def M3861 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n3861 : R M3861 G := by
  apply branch u v required M3861 false P8
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,1,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[2,0,-2,2,0,3,1],[1,0,-1,1,0,1,1],[2,0,-2,2,0,2,1]] (target:=M3860) (by rfl) n3860
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M3868 : List V := [(1,0,0,0,0,0,0,16),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,12),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,16),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,20)]
theorem n3868 : R M3868 G := by
  apply branch u v required M3868 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,8,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,0,0,-4,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,0,0,-1],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,0,0,0,-1],[1,0,0,1,1,0,0,0,-1],[0,0,0,0,0,1,0,0,0],[1,0,0,1,0,0,1,0,-1],[0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0,0,1]] (target:=M3867) (by rfl) n3867
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-8,-8,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,0,-4,4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,-8,0,0,8,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-24,23,0,0,-24,-24,24,0,-16] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,-24,24,0,0,0,-24,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-8,0,8,8,0,-8,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,8,-8,-8,0,0,4] (by decide +kernel) (by rfl)
def M3894 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,4,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,2,0),(0,0,0,0,0,0,0,4)]
theorem n3894 : R M3894 G := by
  apply branch u v required M3894 false P117
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[2,-2,1,0,2,0,-1],[-1,1,0,1,-1,0,1],[1,-1,0,0,2,0,-1],[-1,1,0,0,-1,1,1],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M3887) (by rfl) n3887
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1]] (target:=M3893) (by rfl) n3893
def M3901 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n3901 : R M3901 G := by
  exact symmetry u v required M3901 M1169 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-3,0,3,0],[-1,1,0,0,-2,0,2,0],[-1,0,0,1,-4,0,4,-1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,2,0],[0,0,0,0,-3,1,2,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n1169
def M3909 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,4),(0,0,0,0,2,0,2,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,4,6)]
theorem n3909 : R M3909 G := by
  apply branch u v required M3909 false P8
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,1,0],[-2,2,1,-2,0,-2,2,1],[-1,1,0,0,0,-1,1,0],[-1,1,0,-1,1,-1,1,0],[-1,1,0,-1,0,0,1,0],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,-1,1,1],[-2,2,0,-2,0,-2,2,1]] (target:=M3908) (by rfl) n3908
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M3938 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3938 : R M3938 G := by
  exact symmetry u v required M3938 M1426 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-4,0,3,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-2,1,1,0],[0,0,0,0,-5,0,4,0]] (by rfl) n1426
def M3963 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,4,0,4,-8),(0,0,0,0,0,2,-4,2)]
theorem n3963 : R M3963 G := by
  apply branch u v required M3963 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M3962) (by rfl) n3962
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3971 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-6,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,-8,4)]
theorem n3971 : R M3971 G := by
  apply branch u v required M3971 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[-1,0,2,0,-1,1,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,1,0],[0,0,0,0,0,1,0],[-2,0,2,0,-2,2,1],[-1,0,1,0,-1,1,0]] (target:=M3970) (by rfl) n3970
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,0,2] (by decide +kernel) (by rfl)
def M4002 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-6,2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n4002 : R M4002 G := by
  apply branch u v required M4002 false P89
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[1,-1,0,0,1,0,0],[-2,2,0,0,-2,0,1]] (target:=M4001) (by rfl) n4001
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M4020 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n4020 : R M4020 G := by
  apply branch u v required M4020 false P107
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,0],[-2,0,-2,0,1,0,0],[-3,0,-3,0,0,1,0],[-4,0,-4,0,0,0,1],[-1,0,-1,0,0,0,0]] (target:=M4010) (by rfl) n4010
  · exact castRows u v required _ [[1,1,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,-1,1,0,-1],[-1,0,0,-1,0,1,-1],[-3,0,0,-3,0,0,-1],[-2,0,0,-2,0,0,-1]] (target:=M4015) (by rfl) n4015
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,0,-1] (by decide +kernel) (by rfl)
def M4031 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-6,4),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n4031 : R M4031 G := by
  apply branch u v required M4031 false P89
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,1,-1],[-1,0,0,0,-1,0,1],[2,0,0,0,2,0,-1]] (target:=M4028) (by rfl) n4028
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
def M4047 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4047 : R M4047 G := by
  apply branch u v required M4047 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4045) (by rfl) n4045
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4063 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n4063 : R M4063 G := by
  exact symmetry u v required M4063 M3104 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,1,0,0,0,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,2,-1]] (by rfl) n3104
def M4073 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n4073 : R M4073 G := by
  exact symmetry u v required M4073 M1294 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,1],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n1294
def M4091 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4091 : R M4091 G := by
  apply branch u v required M4091 false P9
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4089) (by rfl) n4089
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4131 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4131 : R M4131 G := by
  apply branch u v required M4131 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-4,-1,2,-1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,3,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4107) (by rfl) n4107
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,3,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,4,2,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,2,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4110) (by rfl) n4110
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,2,-2,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,2,0,-1,1,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4121) (by rfl) n4121
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,2,0,0,1,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4130) (by rfl) n4130
def M4179 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n4179 : R M4179 G := by
  apply branch u v required M4179 true P6
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,-3,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,3,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-12,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4150) (by rfl) n4150
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,3,0,1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,-2,0,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,2,0,0,0,1,0,-2],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4166) (by rfl) n4166
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,4,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,2,0,1,0,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4171) (by rfl) n4171
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,2,0,0,1,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4178) (by rfl) n4178
def M4210 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4210 : R M4210 G := by
  apply branch u v required M4210 false P9
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[1,0,0,0,1,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-2,0,2,0,-2,-1,1],[-2,0,2,0,-2,-1,0]] (target:=M4208) (by rfl) n4208
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M4213 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n4213 : R M4213 G := by
  exact symmetry u v required M4213 M3652 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0,0],[0,0,0,1,0,-1,0],[0,0,1,0,0,1,-1],[0,1,0,0,0,0,0],[0,0,0,0,1,-2,1],[0,0,0,0,0,-2,1],[0,0,0,0,0,-1,1]] (by rfl) n3652
def M4238 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8)]
theorem n4238 : R M4238 G := by
  apply branch u v required M4238 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M4227) (by rfl) n4227
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,-1,1],[-2,0,2,-2,0,-2,1]] (target:=M4237) (by rfl) n4237
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M4240 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4240 : R M4240 G := by
  exact symmetry u v required M4240 M4089 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[0,1,0,0,0,2],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n4089
def M4250 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-12)]
theorem n4250 : R M4250 G := by
  exact symmetry u v required M4250 M4227 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-2,0],[0,0,0,1,0,1,-1],[0,0,1,0,0,0,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-2,0],[0,0,0,0,0,-4,1],[0,0,0,0,0,-3,1]] (by rfl) n4227
def M4266 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4266 : R M4266 G := by
  apply branch u v required M4266 false P7
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,-1],[2,-2,0,2,1,-1],[2,-2,0,2,1,-2]] (target:=M4264) (by rfl) n4264
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,1,0],[-2,0,2,0,1,1],[-2,0,2,0,1,0]] (target:=M4264) (by rfl) n4264
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4265) (by rfl) n4265
def M4270 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n4270 : R M4270 G := by
  exact symmetry u v required M4270 M2175 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n2175
def M4277 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n4277 : R M4277 G := by
  exact symmetry u v required M4277 M1284 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n1284
def M4278 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,8,-10),(0,0,0,0,0,0,12,-12)]
theorem n4278 : R M4278 G := by
  exact symmetry u v required M4278 M4237 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-3,2],[0,0,0,1,0,-2,1],[0,0,1,0,0,0,0],[0,1,0,0,0,-1,1],[0,0,0,0,1,-3,2],[0,0,0,0,0,-5,4],[0,0,0,0,0,-6,5]] (by rfl) n4237
def M4284 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8),(0,0,0,0,0,0,6,-6)]
theorem n4284 : R M4284 G := by
  apply branch u v required M4284 false P63
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,-2,0],[1,1,1,0,0,0,-1,0],[1,1,0,1,0,0,-1,0],[0,0,0,0,1,0,0,0],[3,3,0,0,0,1,-3,1],[2,2,0,0,0,0,-1,0],[2,2,0,0,0,0,-2,1],[3,3,0,0,0,0,-3,1]] (target:=M4279) (by rfl) n4279
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,-1,0],[2,0,1,0,2,0,-2,1],[2,0,0,1,2,0,-2,1],[0,0,0,0,1,0,0,0],[3,0,0,0,3,1,-3,2],[1,0,0,0,1,0,0,0],[1,0,0,0,1,0,-1,1],[3,0,0,0,3,0,-3,2]] (target:=M4283) (by rfl) n4283
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,0,0],[1,-1,1,0,1,0,0,0],[1,-1,0,1,1,0,0,0],[0,0,0,0,1,0,0,0],[3,-3,0,0,3,1,0,1],[2,-2,0,0,2,0,1,0],[2,-2,0,0,2,0,0,1],[3,-3,0,0,3,0,0,1]] (target:=M4279) (by rfl) n4279
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M4306 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,4,0)]
theorem n4306 : R M4306 G := by
  apply branch u v required M4306 false P30
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,-1,1,0,0,1,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,1,0,0,0,-1,1,0],[0,0,0,0,0,0,0,1]] (target:=M4300) (by rfl) n4300
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,2,0,-1,0,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M4300) (by rfl) n4300
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M4313 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,0,-4)]
theorem n4313 : R M4313 G := by
  apply branch u v required M4313 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[0,0,0,0,0,0,1],[1,1,0,0,0,-1,0]] (target:=M4310) (by rfl) n4310
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M4312) (by rfl) n4312
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,-1],[-1,1,-1,0,0,1,-1],[-1,1,-1,0,0,0,0],[-2,2,-2,0,0,0,-1]] (target:=M4312) (by rfl) n4312
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,0]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4315 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n4315 : R M4315 G := by
  apply branch u v required M4315 false P7
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[-1,1,1,-1,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,0],[2,-2,0,2,0,1,0],[2,-2,0,2,0,0,1],[1,-1,0,1,0,0,0]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[1,0,0,0,1,-1,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,1,0],[-2,0,2,0,-2,3,0],[-2,0,2,0,-2,2,1],[-1,0,1,0,-1,1,0]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M4337 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n4337 : R M4337 G := by
  apply branch u v required M4337 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M4332) (by rfl) n4332
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M4332) (by rfl) n4332
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-1,-2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M4336) (by rfl) n4336
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,-1] (by decide +kernel) (by rfl)
def M4344 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,2,6,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n4344 : R M4344 G := by
  apply branch u v required M4344 false P10
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M4208) (by rfl) n4208
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M4343) (by rfl) n4343
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,1,0,1,1],[0,0,0,0,0,0,1]] (target:=M4208) (by rfl) n4208
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-3,2,-2,0] (by decide +kernel) (by rfl)
def M4350 : List V := [(1,0,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4350 : R M4350 G := by
  apply branch u v required M4350 false P10
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
#print axioms n3494
end Sun34.PaperC.Five
