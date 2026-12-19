import CGenF5Level12
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5116 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0)]
theorem n5116 : R M5116 G := by
  apply branch u v required M5116 false P14
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[-1,0,0],[0,0,1]] (target:=M3464) (by rfl) n3464
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,0]] (target:=M3465) (by rfl) n3465
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[0,0,1]] (target:=M3983) (by rfl) n3983
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,1,-1]] (target:=M4363) (by rfl) n4363
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,1,0]] (target:=M4364) (by rfl) n4364
  · exact castRows u v required _ [[0,1,0],[1,0,1],[0,0,1]] (target:=M4924) (by rfl) n4924
  · exact castRows u v required _ [[0,1,0],[1,0,0],[0,0,1]] (target:=M5114) (by rfl) n5114
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,1]] (target:=M5115) (by rfl) n5115
def M9023 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,2,0)]
theorem n9023 : R M9023 G := by
  apply branch u v required M9023 false P7
  apply ten
  · exact castRows u v required _ [[-1,0,0],[-1,-1,1],[1,1,0]] (target:=M7050) (by rfl) n7050
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1],[-1,0,0],[1,0,1]] (target:=M7452) (by rfl) n7452
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,0]] (target:=M7772) (by rfl) n7772
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[0,0,1]] (target:=M7773) (by rfl) n7773
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[1,-1,1]] (target:=M8045) (by rfl) n8045
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[1,0,1],[0,0,1]] (target:=M8369) (by rfl) n8369
  · exact castRows u v required _ [[0,1,0],[1,0,0],[0,0,1]] (target:=M8772) (by rfl) n8772
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,1]] (target:=M9022) (by rfl) n9022
def M10657 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,2,0,0,-2)]
theorem n10657 : R M10657 G := by
  exact symmetry u v required M10657 M10656 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0],[0,1]] (by rfl) n10656
def M11331 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,-1,0,0,2,-2)]
theorem n11331 : R M11331 G := by
  apply branch u v required M11331 false P14
  apply ten
  · exact castRows u v required _ [[-1,0,0],[0,0,1],[1,1,0]] (target:=M10658) (by rfl) n10658
  · exact castRows u v required _ [[0,1,0],[-1,0,0],[0,0,1]] (target:=M10659) (by rfl) n10659
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[-1,0,1],[-1,0,0]] (target:=M3465) (by rfl) n3465
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[0,0,1]] (target:=M10765) (by rfl) n10765
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[-1,1,-1]] (target:=M11015) (by rfl) n11015
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[1,0,1],[0,0,1]] (target:=M11190) (by rfl) n11190
  · exact castRows u v required _ [[0,1,0],[1,0,0],[0,0,1]] (target:=M11330) (by rfl) n11330
  · exact castRows u v required _ [[-1,1,1],[0,0,1],[1,0,-1]] (target:=M10658) (by rfl) n10658
#print axioms n5116
end Sun34.PaperC.Five
