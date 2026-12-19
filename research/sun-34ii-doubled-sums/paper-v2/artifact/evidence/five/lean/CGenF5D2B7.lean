import CGenF5Level1
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8432 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0),(0,0,0,0,0,0,0,4)]
theorem n8432 : R M8432 G := by
  exact symmetry u v required M8432 M1457 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (by rfl) n1457
def M8460 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-12)]
theorem n8460 : R M8460 G := by
  apply branch u v required M8460 false P97
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,0,-1],[0,0,1,0,0,0,0,0],[1,1,0,1,0,0,0,-1],[1,1,0,0,1,0,0,-1],[1,1,0,0,0,1,0,-1],[2,2,0,0,0,0,1,-1],[3,3,0,0,0,0,0,-1],[2,2,0,0,0,0,0,-1]] (target:=M8455) (by rfl) n8455
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,-3,0] (by decide +kernel) (by rfl)
def M8474 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,4,0,-4,2),(0,0,0,0,6,0,-6,0),(0,0,0,0,0,2,-4,2)]
theorem n8474 : R M8474 G := by
  apply branch u v required M8474 false P31
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[0,0,1,0,0,0,0],[2,0,2,1,0,-1,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[3,0,3,0,0,-1,1],[3,0,3,0,0,-1,0]] (target:=M8468) (by rfl) n8468
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,0],[2,0,0,2,1,-2,0],[2,0,0,2,0,-1,0],[3,0,0,3,0,-2,1],[3,0,0,3,0,-2,0]] (target:=M8470) (by rfl) n8470
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,-1],[2,-2,2,0,1,0,-2],[2,-2,2,0,0,1,-2],[3,-3,3,0,0,1,-2],[3,-3,3,0,0,1,-3]] (target:=M8470) (by rfl) n8470
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8483 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,2,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,4,8)]
theorem n8483 : R M8483 G := by
  apply branch u v required M8483 false P87
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,2,1],[0,0,1,0,0,0,0,0],[-1,1,0,1,-1,0,1,0],[-1,1,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,1,1],[-2,2,0,0,-2,0,2,1]] (target:=M8482) (by rfl) n8482
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M8506 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-12)]
theorem n8506 : R M8506 G := by
  apply branch u v required M8506 false P108
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,2,-1],[0,0,1,0,0,0,0,0],[1,1,0,1,0,0,1,-1],[1,1,0,0,1,0,1,-1],[3,3,0,0,0,1,3,-2],[2,2,0,0,0,0,3,-1],[3,3,0,0,0,0,3,-1],[2,2,0,0,0,0,2,-1]] (target:=M8501) (by rfl) n8501
  · exact castRows u v required _ [[1,1,1,0,0,0,0,0],[0,0,1,0,0,0,0,0],[2,0,2,1,0,0,0,0],[2,0,2,0,1,0,0,0],[3,0,3,0,0,1,0,0],[1,0,1,0,0,0,1,0],[3,0,3,0,0,0,0,1],[1,0,1,0,0,0,0,0]] (target:=M8503) (by rfl) n8503
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,-2,1],[0,0,1,0,0,0,0,0],[1,-1,1,1,0,0,-1,0],[1,-1,1,0,1,0,-1,0],[3,-3,3,0,0,1,-3,1],[2,-2,2,0,0,0,-1,1],[3,-3,3,0,0,0,-3,2],[2,-2,2,0,0,0,-2,1]] (target:=M8501) (by rfl) n8501
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,-2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M8531 : List V := [(1,0,0,0,0,2,-4,0),(0,1,0,0,0,0,-4,2),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,2,-6,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-8,0)]
theorem n8531 : R M8531 G := by
  apply branch u v required M8531 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[-2,-2,1,0,0,2,-1],[-2,-2,0,1,0,2,-1],[-1,-1,0,0,1,1,-1],[-1,-1,0,0,0,2,-1],[-1,-1,0,0,0,1,0],[-2,-2,0,0,0,2,-1]] (target:=M8523) (by rfl) n8523
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[-2,0,-1,0,0,2,-1],[-2,0,-2,1,0,2,-1],[-1,0,-1,0,1,1,-1],[-1,0,-1,0,0,2,-1],[-1,0,-1,0,0,1,0],[-2,0,-2,0,0,2,-1]] (target:=M8526) (by rfl) n8526
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M8574 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,2,0,2,0),(0,0,0,0,4,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n8574 : R M8574 G := by
  apply branch u v required M8574 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,1,-1],[0,0,0,0,1,0,0],[1,-1,1,0,0,2,-1],[1,-1,1,0,0,1,0],[1,-1,1,0,0,1,-1]] (target:=M8570) (by rfl) n8570
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M8591 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-4),(0,0,0,0,2,0,4,-10),(0,0,0,0,0,2,2,-8),(0,0,0,0,0,0,6,-12)]
theorem n8591 : R M8591 G := by
  apply branch u v required M8591 false P12
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,-2,-1],[1,0,1,-1,1,0,-1,-1],[0,0,0,1,0,0,0,0],[1,0,0,-1,2,0,-1,-1],[1,0,0,-1,1,1,-1,-1],[2,0,0,-2,2,0,-1,-1],[1,0,0,-1,1,0,-1,0],[3,0,0,-3,3,0,-3,-1]] (target:=M8590) (by rfl) n8590
def M8595 : List V := [(1,0,0,0,0,0,8,-8),(0,1,0,0,0,0,6,-6),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-8),(0,0,0,0,0,0,10,-12)]
theorem n8595 : R M8595 G := by
  apply branch u v required M8595 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1,0],[2,0,-1,0,2,2,-2,1],[3,0,-3,1,3,3,-3,2],[0,0,0,0,1,0,0,0],[4,0,-4,0,4,5,-4,3],[3,0,-3,0,3,3,-2,2],[1,0,-1,0,1,1,-1,1],[5,0,-5,0,5,5,-5,4]] (target:=M8594) (by rfl) n8594
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0,1] (by decide +kernel) (by rfl)
def M8611 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,0)]
theorem n8611 : R M8611 G := by
  apply branch u v required M8611 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,-2,0,2,0,-2],[-2,0,3,-2,0,2,0,-2],[-1,0,1,0,0,1,0,-1],[-1,0,1,-1,1,1,0,-1],[-1,0,1,-1,0,2,0,-1],[-1,0,1,-1,0,1,1,-1],[-2,0,2,-2,0,2,0,-1],[-3,0,3,-3,0,3,0,-2]] (target:=M8609) (by rfl) n8609
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,1,-1],[1,0,1,-1,1,0,1,-1],[2,0,0,-1,2,0,2,-1],[2,0,0,-2,3,0,2,-1],[2,0,0,-2,2,1,2,-1],[2,0,0,-2,2,0,3,-1],[1,0,0,-1,1,0,1,0],[3,0,0,-3,3,0,3,-1]] (target:=M8610) (by rfl) n8610
def M8628 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,-6,0),(0,0,1,0,2,2,-6,-2),(0,0,0,1,2,0,-2,0),(0,0,0,0,4,2,-6,-2),(0,0,0,0,0,4,-8,-2)]
theorem n8628 : R M8628 G := by
  apply branch u v required M8628 false P86
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[3,0,-2,0,3,-3,3],[3,0,-3,1,3,-3,3],[1,0,-1,0,2,-1,1],[3,0,-3,0,3,-2,3],[4,0,-4,0,4,-4,5],[1,0,-1,0,1,-1,1]] (target:=M8627) (by rfl) n8627
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,0,-1] (by decide +kernel) (by rfl)
def M8718 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,0,0,4)]
theorem n8718 : R M8718 G := by
  apply branch u v required M8718 false P73
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,1,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M8710) (by rfl) n8710
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,0,1,0,0],[-1,0,0,1,-1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M8713) (by rfl) n8713
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8746 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,8),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,2,2)]
theorem n8746 : R M8746 G := by
  apply branch u v required M8746 false P79
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M8745) (by rfl) n8745
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8767 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,4),(0,0,1,0,0,-2,0,2),(0,0,0,1,0,2,0,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,2,0)]
theorem n8767 : R M8767 G := by
  apply branch u v required M8767 false P48
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,-1,1,0,-1],[0,0,0,0,0,0,1]] (target:=M8766) (by rfl) n8766
def M8794 : List V := [(1,0,0,0,0,0,12,-4),(0,1,0,0,0,0,16,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,18,-6)]
theorem n8794 : R M8794 G := by
  apply branch u v required M8794 false P73
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-6,7,0,-6,0,0,0,-4],[-2,2,1,-2,0,0,0,-2],[-7,7,0,-6,0,0,0,-4],[-5,5,0,-5,1,0,0,-3],[-3,3,0,-3,0,1,0,-2],[-3,3,0,-3,0,0,1,-2],[-2,2,0,-2,0,0,0,-1],[-9,9,0,-9,0,0,0,-5]] (target:=M8793) (by rfl) n8793
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,1,-1] (by decide +kernel) (by rfl)
def M8806 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8806 : R M8806 G := by
  apply branch u v required M8806 false P73
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M8801) (by rfl) n8801
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,1,0,1,1,0],[-2,2,-2,0,0,-1,0],[-2,2,-2,0,0,-2,1],[-1,1,-1,0,0,-1,0]] (target:=M8804) (by rfl) n8804
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,-1] (by decide +kernel) (by rfl)
def M8841 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,-2,6,-2),(0,0,0,0,0,0,8,-4)]
theorem n8841 : R M8841 G := by
  apply branch u v required M8841 false P33
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M8833) (by rfl) n8833
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[0,0,0,0,0,0,1]] (target:=M8837) (by rfl) n8837
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8890 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,4,2,-4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,6,-6,0)]
theorem n8890 : R M8890 G := by
  apply branch u v required M8890 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-3,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,-1,0],[-1,0,0,2,-1,1,-1],[-1,0,0,1,0,1,-1],[3,0,0,-3,3,-2,1],[2,0,0,-2,2,-2,1],[3,0,0,-3,3,-3,1]] (target:=M8889) (by rfl) n8889
def M8931 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,-4,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-10,4)]
theorem n8931 : R M8931 G := by
  apply branch u v required M8931 false P113
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,-1,0],[-1,0,0,-1,1,-1,0],[-1,0,0,-1,0,0,0],[-2,0,0,-2,0,-2,1],[-1,0,0,-1,0,-1,0]] (target:=M8927) (by rfl) n8927
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,-1,1,-1,0],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,-1,1],[-1,0,1,-1,0,-1,0]] (target:=M8930) (by rfl) n8930
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M8957 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,10,-8),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,14,-14)]
theorem n8957 : R M8957 G := by
  apply branch u v required M8957 false P42
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[6,0,7,0,0,-6,0,-5],[5,0,5,1,0,-5,0,-4],[2,0,2,0,1,-2,0,-2],[7,0,7,0,0,-6,0,-5],[1,0,1,0,0,-1,1,-1],[3,0,3,0,0,-3,0,-2],[7,0,7,0,0,-7,0,-5]] (target:=M8953) (by rfl) n8953
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [15,-14,-1,15,0,0,15,-10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-10,11,-1,0,-10,0,0,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,2,0,-1,0,0,-1],[-2,0,2,1,-2,0,0,-1],[-5,0,5,0,-4,0,0,-2],[-7,0,7,0,-7,1,0,-2],[-6,0,6,0,-6,0,1,-2],[-4,0,4,0,-4,0,0,-1],[-7,0,7,0,-7,0,0,-2]] (target:=M8956) (by rfl) n8956
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [15,1,-1,-15,15,0,-15,5] (by decide +kernel) (by rfl)
def M8963 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n8963 : R M8963 G := by
  apply branch u v required M8963 false P27
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,1,0,0,1,-1,0,-1],[2,2,0,0,0,-1,0,-1],[1,1,0,0,0,-1,1,-1],[1,1,0,0,0,-1,0,0],[2,2,0,0,0,-2,0,-1]] (target:=M8961) (by rfl) n8961
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,1,-2] (by decide +kernel) (by rfl)
def M8967 : List V := [(1,0,0,0,0,2,-4,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-6,2)]
theorem n8967 : R M8967 G := by
  apply branch u v required M8967 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,-4,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1],[1,-1,2,0,0,0,-1],[2,-2,2,1,0,0,-1],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,-1],[1,-1,1,0,0,0,0],[2,-2,2,0,0,0,-1]] (target:=M8965) (by rfl) n8965
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,4,-2] (by decide +kernel) (by rfl)
def M8989 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-12)]
theorem n8989 : R M8989 G := by
  apply branch u v required M8989 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,2,1,0,0,-2,0,0],[1,1,0,1,0,-1,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[3,3,0,0,0,-3,0,1],[1,1,0,0,0,-1,0,0]] (target:=M8985) (by rfl) n8985
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,2,0] (by decide +kernel) (by rfl)
def M9013 : List V := [(1,0,0,0,0,2,-6,2),(0,1,0,0,0,2,-4,0),(0,0,1,0,0,0,-4,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-10,2)]
theorem n9013 : R M9013 G := by
  apply branch u v required M9013 false P69
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,-2],[1,0,2,0,0,1,-2],[2,0,2,1,0,2,-3],[2,0,2,0,1,2,-3],[1,0,1,0,0,2,-2],[1,0,1,0,0,1,-1],[2,0,2,0,0,2,-3]] (target:=M9011) (by rfl) n9011
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1],[-1,0,2,-1,0,1,-1],[-1,0,1,0,0,1,-1],[-1,0,1,-1,1,1,-1],[-1,0,1,-1,0,2,-1],[-2,0,2,-2,0,2,-1],[-1,0,1,-1,0,1,-1]] (target:=M9012) (by rfl) n9012
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M9066 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9066 : R M9066 G := by
  apply branch u v required M9066 false P9
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,0,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9064) (by rfl) n9064
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
def M9090 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,0,4)]
theorem n9090 : R M9090 G := by
  apply branch u v required M9090 false P8
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,1,-1,0],[0,0,0,0,0,0,0,1]] (target:=M9089) (by rfl) n9089
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M9092 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,-4)]
theorem n9092 : R M9092 G := by
  exact symmetry u v required M9092 M7572 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n7572
def M9097 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,4,-4)]
theorem n9097 : R M9097 G := by
  apply branch u v required M9097 false P9
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,0,-1,0,1,0],[0,0,0,0,0,0,1,0],[-1,1,0,0,-1,-1,1,1],[-1,1,0,0,-1,-1,1,0]] (target:=M9089) (by rfl) n9089
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M9110 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n9110 : R M9110 G := by
  apply branch u v required M9110 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[1,1,0,0,0,-1,0,1],[1,1,0,0,0,-1,0,0]] (target:=M9109) (by rfl) n9109
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,0,0] (by decide +kernel) (by rfl)
def M9138 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n9138 : R M9138 G := by
  apply branch u v required M9138 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[0,0,1,0,0,0,0,0],[1,0,0,1,1,-1,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[2,0,0,0,2,-2,0,1],[1,0,0,0,1,-1,0,0]] (target:=M9137) (by rfl) n9137
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M9145 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,6,-6)]
theorem n9145 : R M9145 G := by
  apply branch u v required M9145 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[2,2,0,1,0,-2,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[2,2,0,0,0,-2,0,1],[3,3,0,0,0,-3,0,1]] (target:=M9141) (by rfl) n9141
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,-1,0,-1],[2,0,0,2,1,-2,0,-1],[2,0,0,2,0,-1,0,-1],[2,0,0,2,0,-2,1,-1],[1,0,0,1,0,-1,0,0],[3,0,0,3,0,-3,0,-1]] (target:=M9143) (by rfl) n9143
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,0,0],[-2,2,0,-2,1,0,0,1],[-2,2,0,-2,0,1,0,1],[-2,2,0,-2,0,0,1,1],[-1,1,0,-1,0,0,0,1],[-3,3,0,-3,0,0,0,2]] (target:=M9143) (by rfl) n9143
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,1,6,-7,0,0,3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-1,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M9153 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n9153 : R M9153 G := by
  apply branch u v required M9153 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[1,1,0,0,0,-1,0,1],[1,1,0,0,0,-1,0,0]] (target:=M9152) (by rfl) n9152
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1,0] (by decide +kernel) (by rfl)
def M9159 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,12,-12)]
theorem n9159 : R M9159 G := by
  apply branch u v required M9159 false P27
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,-1],[0,0,1,0,0,0,0,0],[2,2,0,1,0,-2,0,-1],[1,1,0,0,1,-1,0,-1],[2,2,0,0,0,-1,0,-1],[2,2,0,0,0,-2,1,-1],[1,1,0,0,0,-1,0,0],[3,3,0,0,0,-3,0,-1]] (target:=M9155) (by rfl) n9155
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,-2,0,-1],[0,0,1,0,0,0,0,0],[3,0,0,4,0,-3,0,-1],[1,0,0,1,1,-1,0,-1],[4,0,0,4,0,-3,0,-1],[4,0,0,4,0,-4,1,-1],[1,0,0,1,0,-1,0,0],[6,0,0,6,0,-6,0,-1]] (target:=M9157) (by rfl) n9157
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,0,-1],[0,0,1,0,0,0,0,0],[-3,3,0,-2,0,0,0,-1],[-1,1,0,-1,1,0,0,-1],[-4,4,0,-4,0,1,0,-1],[-4,4,0,-4,0,0,1,-1],[-1,1,0,-1,0,0,0,0],[-6,6,0,-6,0,0,0,-1]] (target:=M9157) (by rfl) n9157
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,2,-2] (by decide +kernel) (by rfl)
def M9174 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,8,-8)]
theorem n9174 : R M9174 G := by
  apply branch u v required M9174 false P35
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[0,0,1,0,0,0,0,0],[1,0,0,1,1,-1,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[2,0,0,0,2,-2,1,0],[2,0,0,0,2,-2,0,1],[1,0,0,0,1,-1,0,0]] (target:=M9173) (by rfl) n9173
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M9182 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n9182 : R M9182 G := by
  apply branch u v required M9182 false P26
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,-1],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,-1],[0,0,0,0,1,0,0,0],[2,2,0,0,0,-1,0,-1],[2,2,0,0,0,-2,1,-1],[1,1,0,0,0,-1,0,0],[2,2,0,0,0,-2,0,-1]] (target:=M9179) (by rfl) n9179
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,-3,0] (by decide +kernel) (by rfl)
def M9201 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n9201 : R M9201 G := by
  apply branch u v required M9201 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-4,0,0,3,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9196) (by rfl) n9196
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
def M9210 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,8,-8)]
theorem n9210 : R M9210 G := by
  apply branch u v required M9210 false P102
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,0,3,0,0,0],[0,0,1,0,0,0,0,0],[2,0,0,1,2,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,1,0,0],[3,0,0,0,3,0,1,0],[3,0,0,0,3,0,0,1],[4,0,0,0,4,0,0,1]] (target:=M9208) (by rfl) n9208
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,-1,2] (by decide +kernel) (by rfl)
def M9225 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n9225 : R M9225 G := by
  apply branch u v required M9225 false P109
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M9219) (by rfl) n9219
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[2,0,0,2,1,-1,0],[-1,0,0,-1,0,1,0],[-2,0,0,-2,0,1,1],[-2,0,0,-2,0,1,0]] (target:=M9222) (by rfl) n9222
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[0,0,1,0,0,0,0],[1,0,-1,1,1,0,0],[-2,0,2,0,-1,-1,0],[1,0,-1,0,1,1,0],[2,0,-2,0,2,1,1],[2,0,-2,0,2,1,0]] (target:=M9222) (by rfl) n9222
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M9260 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,2),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,2,-2,0),(0,0,0,0,0,0,0,4)]
theorem n9260 : R M9260 G := by
  apply branch u v required M9260 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,0,0],[1,1,0,0,0,1,0],[1,1,0,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M9250) (by rfl) n9250
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,1],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,-1],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[-2,0,0,-2,0,1,1],[0,0,0,0,0,0,1]] (target:=M9255) (by rfl) n9255
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M9293 : List V := [(1,0,0,0,0,4,2,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,2,-8),(0,0,0,0,0,0,4,-4)]
theorem n9293 : R M9293 G := by
  apply branch u v required M9293 false P113
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,0,-1],[0,0,1,0,0,0,0,0],[1,0,0,1,1,0,0,-1],[1,0,0,0,2,0,0,-1],[2,0,0,0,2,1,0,-1],[3,0,0,0,3,0,1,-2],[1,0,0,0,1,0,0,0],[2,0,0,0,2,0,0,-1]] (target:=M9291) (by rfl) n9291
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,8,-8,0,0,0,-3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-5,6,-1,-5,0,-5,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,2,-1,2,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,1,0] (by decide +kernel) (by rfl)
def M9300 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,6,-4,-4),(0,0,0,0,0,8,-4,-4)]
theorem n9300 : R M9300 G := by
  apply branch u v required M9300 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[2,0,2,0,1,-2,1],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[4,0,4,0,0,-4,3]] (target:=M9296) (by rfl) n9296
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0] (by decide +kernel) (by rfl)
def M9316 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,2),(0,0,0,1,2,0,0,2),(0,0,0,0,4,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n9316 : R M9316 G := by
  apply branch u v required M9316 false P15
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1,0,1],[0,0,1,0,0,0,0,0],[1,0,-1,2,0,-1,0,1],[1,0,-1,1,1,-1,0,1],[1,0,-1,1,0,0,0,1],[2,0,-2,2,0,-1,0,2],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9315) (by rfl) n9315
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0,-1] (by decide +kernel) (by rfl)
def M9435 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,0),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,0,0)]
theorem n9435 : R M9435 G := by
  apply branch u v required M9435 false P12
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-2,2,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,1],[-2,0,0,2,-1,0,2],[-2,0,0,2,-2,1,2],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,1]] (target:=M9434) (by rfl) n9434
def M9462 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,0,0,2),(0,0,0,1,4,2,0,0),(0,0,0,0,6,0,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9462 : R M9462 G := by
  apply branch u v required M9462 false P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,3,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,-1,0,1],[0,0,1,0,0,0,0,0],[1,0,-1,1,1,-1,0,0],[1,0,-1,0,2,-1,0,1],[1,0,-1,0,1,0,0,1],[3,0,-3,0,3,-1,0,2],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9460) (by rfl) n9460
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M9469 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,2,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9469 : R M9469 G := by
  apply branch u v required M9469 false P7
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,0,1,0,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9467) (by rfl) n9467
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M9477 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,2,2,0,0),(0,0,0,0,4,0,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n9477 : R M9477 G := by
  apply branch u v required M9477 false P30
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,0,1,0,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9476) (by rfl) n9476
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M9485 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,0,0,0),(0,0,0,1,4,2,0,2),(0,0,0,0,6,0,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n9485 : R M9485 G := by
  apply branch u v required M9485 false P36
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,3,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9479) (by rfl) n9479
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,1,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,1,-1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9479) (by rfl) n9479
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,-1,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9484) (by rfl) n9484
def M9518 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,12)]
theorem n9518 : R M9518 G := by
  apply branch u v required M9518 false P54
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9516) (by rfl) n9516
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
#print axioms n8432
end Sun34.PaperC.Five
