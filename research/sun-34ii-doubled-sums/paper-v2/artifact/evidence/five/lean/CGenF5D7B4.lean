import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8446 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,-2,0,0,4),(0,0,0,0,0,0,2,-2)]
theorem n8446 : R M8446 G := by
  apply branch u v required M8446 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,0],[0,0,0,0,0,1]] (target:=M8436) (by rfl) n8436
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,1],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M8445) (by rfl) n8445
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8452 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-2,-4)]
theorem n8452 : R M8452 G := by
  exact symmetry u v required M8452 M8202 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n8202
def M8497 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,0,-2)]
theorem n8497 : R M8497 G := by
  apply branch u v required M8497 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,-1,1],[1,0,-1,1,0,0,1],[0,0,0,0,0,0,1],[1,0,-1,1,0,-1,1]] (target:=M8495) (by rfl) n8495
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M8518 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,-2,-2)]
theorem n8518 : R M8518 G := by
  apply branch u v required M8518 false P12
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[1,-1,1,0,1,-1],[1,-1,0,1,1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M8517) (by rfl) n8517
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[-1,0,2,-1,0,-1],[-1,0,1,0,0,-1],[0,0,0,0,1,0],[1,0,-1,1,0,1],[0,0,0,0,0,1]] (target:=M7418) (by rfl) n7418
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8558 : List V := [(1,0,0,0,0,-4,4,2),(0,1,0,0,0,-6,4,4),(0,0,1,0,0,-6,6,2),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,4,-4,-2)]
theorem n8558 : R M8558 G := by
  apply branch u v required M8558 false P19
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M8396) (by rfl) n8396
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,2],[3,-3,4,0,0,3],[3,-3,3,1,0,3],[1,-1,1,0,1,1],[-2,2,-2,0,0,-1],[1,-1,1,0,0,1]] (target:=M8556) (by rfl) n8556
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M8701 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,4,0),(0,0,0,0,4,0,0,-2)]
theorem n8701 : R M8701 G := by
  apply branch u v required M8701 false P82
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-2,0,1,0,-2,1],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-2,0,0,0,-2,1]] (target:=M8688) (by rfl) n8688
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[-2,2,1,0,-2,1],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-2,2,0,0,-2,1]] (target:=M8699) (by rfl) n8699
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0] (by decide +kernel) (by rfl)
def M8732 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,-2)]
theorem n8732 : R M8732 G := by
  apply branch u v required M8732 false P29
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M8718) (by rfl) n8718
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,-1],[-1,0,0,0,0,1],[1,0,0,1,1,-1],[0,0,0,0,0,1],[-1,0,0,-1,0,1]] (target:=M8728) (by rfl) n8728
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8736 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,2)]
theorem n8736 : R M8736 G := by
  exact symmetry u v required M8736 M2103 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,-1],[0,0,0,1,0,-3],[0,1,0,0,0,-4],[0,0,1,0,0,-2],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n2103
def M8815 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8815 : R M8815 G := by
  apply branch u v required M8815 false P79
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8795) (by rfl) n8795
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,2,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8806) (by rfl) n8806
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8814) (by rfl) n8814
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
def M8846 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,-2,-2,2)]
theorem n8846 : R M8846 G := by
  apply branch u v required M8846 false P83
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M8830) (by rfl) n8830
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M8841) (by rfl) n8841
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M8862 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,4,-4),(0,0,0,0,0,2,0,-2)]
theorem n8862 : R M8862 G := by
  apply branch u v required M8862 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1],[0,0,1,0,0,0],[1,-1,1,1,0,1],[1,-1,1,0,1,1],[-1,1,-1,0,0,-1],[0,0,0,0,0,1]] (target:=M8852) (by rfl) n8852
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[1,-1,0,1,1,0],[1,-1,0,0,2,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M8861) (by rfl) n8861
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M8863 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-2,4,0),(0,0,0,0,2,0,0,-2)]
theorem n8863 : R M8863 G := by
  exact symmetry u v required M8863 M2050 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n2050
def M8883 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,0,-2)]
theorem n8883 : R M8883 G := by
  apply branch u v required M8883 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,0],[0,0,0,0,0,0,1],[1,0,-1,0,1,0,0]] (target:=M8495) (by rfl) n8495
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1,0] (by decide +kernel) (by rfl)
def M8897 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n8897 : R M8897 G := by
  exact symmetry u v required M8897 M8202 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n8202
def M8958 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,2,-4,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,-6,2)]
theorem n8958 : R M8958 G := by
  apply branch u v required M8958 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,2,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,2,0,0,1,-1],[1,-1,1,1,0,1,-1],[1,-1,1,0,1,1,-1],[0,0,0,0,0,1,0],[1,-1,1,0,0,1,0],[2,-2,2,0,0,2,-1]] (target:=M8951) (by rfl) n8951
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,-1,0,1,-1],[-1,0,1,0,0,1,-1],[-1,0,1,-1,1,1,-1],[0,0,0,0,0,1,0],[-1,0,1,-1,0,1,0],[-2,0,2,-2,0,2,-1]] (target:=M8957) (by rfl) n8957
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,-1,2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,-1],[1,0,0,0,1,0,-1],[1,0,0,-1,2,0,-1],[0,0,0,0,0,1,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,0,-1]] (target:=M8951) (by rfl) n8951
def M9004 : List V := [(1,0,0,0,0,-4,8,-2),(0,1,0,0,0,-2,6,-2),(0,0,1,0,0,-6,10,-2),(0,0,0,1,0,-6,12,-4),(0,0,0,0,2,4,-8,2)]
theorem n9004 : R M9004 G := by
  apply branch u v required M9004 false P20
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[-2,-2,0,1,0,0],[-2,-2,0,0,1,0],[1,1,0,0,0,1],[-1,-1,0,0,0,0]] (target:=M8990) (by rfl) n8990
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M8996) (by rfl) n8996
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,2],[1,-1,1,1,0,1],[3,-3,0,4,0,3],[3,-3,0,3,1,3],[-2,2,0,-2,0,-1],[1,-1,0,1,0,1]] (target:=M9003) (by rfl) n9003
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1],[-1,0,1,1,-1,1],[-2,0,0,3,-2,2],[-2,0,0,2,-1,2],[1,0,0,-1,1,0],[-1,0,0,1,-1,1]] (target:=M8990) (by rfl) n8990
def M9054 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4)]
theorem n9054 : R M9054 G := by
  apply branch u v required M9054 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,1]] (target:=M9043) (by rfl) n9043
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M9052) (by rfl) n9052
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M9122 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,6,-4,-4),(0,0,0,0,0,10,-4,-6)]
theorem n9122 : R M9122 G := by
  apply branch u v required M9122 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,-1,1],[0,0,0,0,1,0,0],[2,0,0,-2,2,-1,2],[2,0,0,-2,2,-2,3],[1,0,0,-1,1,-1,1]] (target:=M9121) (by rfl) n9121
def M9238 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,0,4,0,-4,0)]
theorem n9238 : R M9238 G := by
  apply branch u v required M9238 false P7
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[-1,-1,0,1,0],[-1,-1,0,0,1],[-2,-2,0,0,1]] (target:=M9161) (by rfl) n9161
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M9188) (by rfl) n9188
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,-1,1,0,1]] (target:=M9191) (by rfl) n9191
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,-1,0,1,0]] (target:=M9228) (by rfl) n9228
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M9234) (by rfl) n9234
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0] (by decide +kernel) (by rfl)
def M9277 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,-2),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,2,-2,-4)]
theorem n9277 : R M9277 G := by
  apply branch u v required M9277 false P103
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,1,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M9260) (by rfl) n9260
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[1,0,0,1,1,-1],[1,0,0,0,2,-1],[1,0,0,0,1,0],[-2,0,0,0,-2,1]] (target:=M9272) (by rfl) n9272
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M9304 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9304 : R M9304 G := by
  exact symmetry u v required M9304 M7163 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n7163
def M9333 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,-2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9333 : R M9333 G := by
  apply branch u v required M9333 false P78
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,1,1,0,-1],[2,0,2,0,1,-2],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M9319) (by rfl) n9319
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9331) (by rfl) n9331
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M9335 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n9335 : R M9335 G := by
  exact symmetry u v required M9335 M4697 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,0,1],[0,0,0,1,0]] (by rfl) n4697
def M9341 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,4),(0,0,0,1,-2,-2,0,6),(0,0,0,0,0,0,2,-2)]
theorem n9341 : R M9341 G := by
  apply branch u v required M9341 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,1],[-1,1,0,0,0,1],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M9340) (by rfl) n9340
  · exact castRows u v required _ [[1,1,-1,1,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M2623) (by rfl) n2623
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M9425 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-4,2,0),(0,0,0,1,2,-2,0,0),(0,0,0,0,4,-4,0,-2)]
theorem n9425 : R M9425 G := by
  apply branch u v required M9425 false P65
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1],[0,0,1,0,0,0],[1,1,0,1,0,-1],[1,1,0,0,1,-1],[1,1,0,0,0,0],[2,2,0,0,0,-1]] (target:=M9405) (by rfl) n9405
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M9422) (by rfl) n9422
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,-1],[0,0,1,0,0,0],[1,0,0,0,1,-1],[1,0,0,-1,2,-1],[1,0,0,-1,1,0],[2,0,0,-2,2,-1]] (target:=M9405) (by rfl) n9405
def M9449 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,-2,0,0,2),(0,0,0,0,0,2,0,0)]
theorem n9449 : R M9449 G := by
  apply branch u v required M9449 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,0],[0,0,0,0,0,1]] (target:=M9435) (by rfl) n9435
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M9441) (by rfl) n9441
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[-1,0,1,-1,1,1],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M9441) (by rfl) n9441
  · exact castRows u v required _ [[1,1,-1,0,1,-1],[0,0,1,0,0,0],[-1,0,1,1,-1,1],[-1,0,1,0,0,1],[-1,0,1,0,-1,1],[0,0,0,0,0,1]] (target:=M9448) (by rfl) n9448
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M9566 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,8,0,-6),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n9566 : R M9566 G := by
  exact symmetry u v required M9566 M6456 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,-1],[0,0,0,1,0,0,-3],[0,1,0,0,0,0,1],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-4],[0,0,0,0,0,0,-1],[0,0,0,0,0,1,-5]] (by rfl) n6456
def M9625 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n9625 : R M9625 G := by
  apply branch u v required M9625 false P76
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,1,1,-1]] (target:=M9611) (by rfl) n9611
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9620) (by rfl) n9620
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M9644 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,4,0,0),(0,0,0,0,2,-2,0,0)]
theorem n9644 : R M9644 G := by
  apply branch u v required M9644 false P103
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M9628) (by rfl) n9628
  · exact castRows u v required _ [[1,1,0,1,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[2,0,0,2,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M9635) (by rfl) n9635
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[-2,0,0,0,-1,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M9641) (by rfl) n9641
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M9804 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,-2)]
theorem n9804 : R M9804 G := by
  apply branch u v required M9804 false P109
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-2,0,-2,1,0,1],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[-2,0,-2,0,0,1]] (target:=M9789) (by rfl) n9789
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M9795) (by rfl) n9795
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,1],[1,-1,1,0,0,0]] (target:=M9801) (by rfl) n9801
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,1],[1,0,-1,1,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,0,1,1]] (target:=M9795) (by rfl) n9795
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M9895 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,-8,10),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-6,8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,-4,2)]
theorem n9895 : R M9895 G := by
  apply branch u v required M9895 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,-1],[-1,0,1,0,-1,0,-1],[-1,0,0,1,-1,0,-1],[-1,0,0,0,0,0,-1],[0,0,0,0,0,1,0],[-1,0,0,0,-1,0,0],[-1,0,0,0,-1,0,-1]] (target:=M9889) (by rfl) n9889
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,-1],[-1,0,1,1,-1,0,-1],[-1,0,0,2,-1,0,-1],[-1,0,0,1,0,0,-1],[0,0,0,0,0,1,0],[-1,0,0,1,-1,0,0],[-1,0,0,1,-1,0,-1]] (target:=M9894) (by rfl) n9894
def M9946 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9946 : R M9946 G := by
  apply branch u v required M9946 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9929) (by rfl) n9929
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9930) (by rfl) n9930
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9945) (by rfl) n9945
def M10010 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,-4,0,6),(0,0,0,0,0,0,2,-2)]
theorem n10010 : R M10010 G := by
  apply branch u v required M10010 false P93
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,1],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[-1,0,0,0,-1,1],[0,0,0,0,0,1]] (target:=M9997) (by rfl) n9997
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[1,-1,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M10003) (by rfl) n10003
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[-2,0,0,3,-2,0],[-3,0,0,3,-2,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M10009) (by rfl) n10009
def M10056 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-4,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,-4,0)]
theorem n10056 : R M10056 G := by
  apply branch u v required M10056 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M10046) (by rfl) n10046
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,-1],[1,0,0,1,1,-1],[1,0,0,0,2,-1],[-1,0,0,0,-1,1]] (target:=M10039) (by rfl) n10039
  · exact castRows u v required _ [[1,0,1,0,0,0],[1,-1,2,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M10050) (by rfl) n10050
  · exact castRows u v required _ [[1,0,0,1,0,0],[1,-1,1,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[0,0,0,0,0,1]] (target:=M10054) (by rfl) n10054
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,-1,0,-1],[-1,0,1,0,0,-1],[-1,0,1,-1,1,-1],[1,0,-1,1,0,1]] (target:=M10039) (by rfl) n10039
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M10080 : List V := [(1,0,0,0,0,0,10,-8),(0,1,0,0,0,0,12,-10),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,-10,8),(0,0,0,0,0,2,2,-4)]
theorem n10080 : R M10080 G := by
  apply branch u v required M10080 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[-1,-1,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,0],[0,0,0,0,0,0,1],[1,1,0,0,0,0,0]] (target:=M10078) (by rfl) n10078
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M10094 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-4,4),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,0,2,-4,2)]
theorem n10094 : R M10094 G := by
  apply branch u v required M10094 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[0,0,0,0,0,1]] (target:=M10084) (by rfl) n10084
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M10093) (by rfl) n10093
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
def M10121 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,-4,8),(0,0,1,0,0,-2,-2,6),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,0,0,-2)]
theorem n10121 : R M10121 G := by
  apply branch u v required M10121 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M10109) (by rfl) n10109
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[-1,1,-1,0,1,0],[0,0,0,0,0,1],[-1,1,-1,0,0,0]] (target:=M10112) (by rfl) n10112
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M10119) (by rfl) n10119
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1] (by decide +kernel) (by rfl)
def M10137 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6)]
theorem n10137 : R M10137 G := by
  apply branch u v required M10137 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,0],[1,0,0,0,1,-1,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,-1,0],[1,0,-1,0,1,0,0],[1,0,-1,0,1,-1,1],[2,0,-2,0,2,-2,1]] (target:=M10136) (by rfl) n10136
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M10188 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,2,2,-2),(0,0,0,0,4,-4,-2,2)]
theorem n10188 : R M10188 G := by
  apply branch u v required M10188 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,1,0,1,0,-1],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M10170) (by rfl) n10170
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1],[0,0,1,0,0,0],[1,0,0,1,1,-1],[0,0,0,0,1,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M10184) (by rfl) n10184
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M10224 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n10224 : R M10224 G := by
  exact symmetry u v required M10224 M6862 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,2,-1],[0,0,0,1,0,3,-1],[0,1,0,0,0,1,0],[0,0,1,0,0,4,-1],[0,0,0,0,1,3,-1],[0,0,0,0,0,4,-1],[0,0,0,0,0,5,-1]] (by rfl) n6862
def M10269 : List V := [(1,0,0,0,0,-4,0,2),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,-10,0,4),(0,0,0,0,2,4,0,-2)]
theorem n10269 : R M10269 G := by
  apply branch u v required M10269 false P43
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-1,-1,1,0,0,1],[0,0,0,1,0,0],[-2,-2,0,0,1,2],[0,0,0,0,0,1],[-1,-1,0,0,0,1]] (target:=M10249) (by rfl) n10249
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1],[-1,0,1,0,-1,1],[0,0,0,1,0,0],[-1,0,0,0,0,1],[0,0,0,0,0,1],[-1,0,0,0,-1,1]] (target:=M10255) (by rfl) n10255
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M10268) (by rfl) n10268
def M10309 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,4,0,0,0),(0,0,0,0,0,2,0,0)]
theorem n10309 : R M10309 G := by
  apply branch u v required M10309 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,-1],[1,0,1,0,0,1],[0,0,0,0,0,1]] (target:=M10296) (by rfl) n10296
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10306) (by rfl) n10306
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M10345 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-2,-4,2)]
theorem n10345 : R M10345 G := by
  apply branch u v required M10345 false P7
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,1],[-1,0,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[2,0,0,2,0,-1]] (target:=M10341) (by rfl) n10341
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,1],[1,-1,0,1,0,0]] (target:=M10343) (by rfl) n10343
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
def M10405 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,4,2,-2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,2,0,-2)]
theorem n10405 : R M10405 G := by
  apply branch u v required M10405 false P59
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M10382) (by rfl) n10382
  · exact castRows u v required _ [[1,1,0,1,0,-1],[0,0,1,0,0,0],[1,0,0,2,0,-1],[1,0,0,1,1,-1],[1,0,0,1,0,0],[2,0,0,2,0,-1]] (target:=M10400) (by rfl) n10400
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
def M10427 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,-2,0,-2)]
theorem n10427 : R M10427 G := by
  apply branch u v required M10427 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-2,2,-1,0,0,-1],[-1,1,-1,1,0,-1],[-3,3,-3,0,1,-2],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M10416) (by rfl) n10416
  · exact castRows u v required _ [[1,0,0,1,0,0],[2,-2,1,2,0,1],[1,-1,0,2,0,0],[3,-3,0,3,1,1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M10425) (by rfl) n10425
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M10468 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,4,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n10468 : R M10468 G := by
  apply branch u v required M10468 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,-1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M10459) (by rfl) n10459
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M10467) (by rfl) n10467
def M10480 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,4,4,-6),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,4,-10),(0,0,0,0,0,6,8,-14)]
theorem n10480 : R M10480 G := by
  apply branch u v required M10480 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,1],[-1,0,0,0,0,0,0],[-2,0,-2,1,0,0,1],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,0],[-1,0,-1,0,0,0,1],[-3,0,-3,0,0,0,2]] (target:=M10470) (by rfl) n10470
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0],[-2,2,-1,0,0,0,0],[-1,1,-1,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,1,0],[-2,2,-2,0,0,0,1],[-3,3,-3,0,0,0,1]] (target:=M10478) (by rfl) n10478
  · exact castRows u v required _ [[-2,3,0,-2,0,-2,1],[-1,1,1,-1,0,-1,0],[-2,2,0,-1,0,-2,1],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,-1,1],[-3,3,0,-3,0,-3,2]] (target:=M10470) (by rfl) n10470
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,0,0],[1,0,-1,0,1,0,1]] (target:=M10479) (by rfl) n10479
  · exact castRows u v required _ [[1,1,0,-1,1,-1,1],[2,0,1,-2,2,-2,2],[1,0,0,0,1,-1,1],[0,0,0,0,1,0,0],[2,0,0,-2,2,-1,2],[2,0,0,-2,2,-2,3],[3,0,0,-3,3,-3,4]] (target:=M10478) (by rfl) n10478
def M10482 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-8,10),(0,0,1,0,0,0,-4,6),(0,0,0,1,0,0,-10,12),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8)]
theorem n10482 : R M10482 G := by
  apply branch u v required M10482 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,3,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0]] (target:=M10470) (by rfl) n10470
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,1],[-1,0,1,1,-1,0,1],[-1,0,0,2,-1,0,1],[-1,0,0,1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,1]] (target:=M9827) (by rfl) n9827
#print axioms n8446
end Sun34.PaperC.Five
