import CGenF5Level1
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M9548 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n9548 : R M9548 G := by
  apply branch u v required M9548 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,2,-1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,0,1,1,0,1,-1],[1,-1,0,1,0,1,1,-1],[1,-1,0,1,0,0,2,-1],[1,-1,0,1,0,0,1,0],[2,-2,0,2,0,0,2,-1]] (target:=M9547) (by rfl) n9547
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M9572 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,4),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9572 : R M9572 G := by
  apply branch u v required M9572 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,2,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,1],[-1,1,0,-1,1,0,1],[-1,1,0,-1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9571) (by rfl) n9571
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,1,0] (by decide +kernel) (by rfl)
def M9587 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n9587 : R M9587 G := by
  apply branch u v required M9587 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[1,-1,0,2,0,0,0],[1,-1,0,1,1,0,0],[1,-1,0,1,0,1,0],[1,-1,0,1,0,0,1],[2,-2,0,2,0,0,1]] (target:=M9585) (by rfl) n9585
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M9593 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n9593 : R M9593 G := by
  apply branch u v required M9593 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,2,0,-1,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,1]] (target:=M9591) (by rfl) n9591
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M9597 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n9597 : R M9597 G := by
  apply branch u v required M9597 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[1,-1,0,1,1,0,0],[1,-1,0,0,2,0,0],[1,-1,0,0,1,1,0],[1,-1,0,0,1,0,1],[2,-2,0,0,2,0,1]] (target:=M9596) (by rfl) n9596
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M9611 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,4,0)]
theorem n9611 : R M9611 G := by
  apply branch u v required M9611 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9603) (by rfl) n9603
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9608) (by rfl) n9608
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M9652 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9652 : R M9652 G := by
  exact symmetry u v required M9652 M6885 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n6885
def M9700 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,-2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,-2,0)]
theorem n9700 : R M9700 G := by
  apply branch u v required M9700 false P62
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,1,0,0,1],[1,-1,0,1,0,0,0]] (target:=M9697) (by rfl) n9697
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M9713 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,0,2,-2,0),(0,0,0,0,0,0,0,4)]
theorem n9713 : R M9713 G := by
  apply branch u v required M9713 false P56
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9707) (by rfl) n9707
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9711) (by rfl) n9711
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M9745 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,-4,-2),(0,0,0,0,0,2,-2,0)]
theorem n9745 : R M9745 G := by
  apply branch u v required M9745 false P62
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-3,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,0,0],[1,0,-1,0,1,-1,1],[1,0,-1,0,1,-1,0]] (target:=M9743) (by rfl) n9743
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M9759 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n9759 : R M9759 G := by
  apply branch u v required M9759 false P40
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,0]] (target:=M9754) (by rfl) n9754
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,1]] (target:=M9756) (by rfl) n9756
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M9827 : List V := [(1,0,0,0,0,0,10,-8),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,12,-12)]
theorem n9827 : R M9827 G := by
  apply branch u v required M9827 false P24
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,-2,0,-2],[1,1,1,0,0,-1,0,-1],[2,2,0,1,0,-2,0,-2],[0,0,0,0,1,0,0,0],[3,3,0,0,0,-2,0,-2],[1,1,0,0,0,-1,1,-1],[2,2,0,0,0,-2,0,-1],[3,3,0,0,0,-3,0,-2]] (target:=M9824) (by rfl) n9824
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,0,4,-4,0,0],[1,0,1,0,1,-1,0,0],[3,0,0,1,3,-3,0,0],[0,0,0,0,1,0,0,0],[2,0,0,0,2,-1,0,0],[4,0,0,0,4,-4,1,0],[6,0,0,0,6,-6,0,1],[1,0,0,0,1,-1,0,0]] (target:=M9826) (by rfl) n9826
  · exact castRows u v required _ [[-4,5,-4,0,0,0,-4,0],[-1,1,0,0,0,0,-1,0],[-3,3,-3,1,0,0,-3,0],[0,0,0,0,1,0,0,0],[-2,2,-2,0,0,1,-2,0],[-4,4,-4,0,0,0,-3,0],[-6,6,-6,0,0,0,-6,1],[-1,1,-1,0,0,0,-1,0]] (target:=M9826) (by rfl) n9826
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,2,-1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,2,0,-3,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M9894 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n9894 : R M9894 G := by
  apply branch u v required M9894 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,0],[0,0,1,0,0,0,0,0],[1,0,1,1,0,-1,0,0],[0,0,0,0,1,0,0,0],[1,0,1,0,0,0,0,0],[1,0,1,0,0,-1,1,0],[1,0,1,0,0,-1,0,1],[2,0,2,0,0,-2,0,1]] (target:=M9893) (by rfl) n9893
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,0] (by decide +kernel) (by rfl)
def M9909 : List V := [(1,0,0,0,0,2,-4,0),(0,1,0,0,0,0,-4,2),(0,0,1,0,0,2,-6,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-8,0)]
theorem n9909 : R M9909 G := by
  apply branch u v required M9909 false P33
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[-2,-2,1,0,0,2,-1],[-1,-1,0,1,0,1,-1],[-2,-2,0,0,1,2,-1],[-1,-1,0,0,0,2,-1],[-1,-1,0,0,0,1,0],[-2,-2,0,0,0,2,-1]] (target:=M9904) (by rfl) n9904
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[-2,0,-1,0,0,2,-1],[-1,0,-1,1,0,1,-1],[-2,0,-2,0,1,2,-1],[-1,0,-1,0,0,2,-1],[-1,0,-1,0,0,1,0],[-2,0,-2,0,0,2,-1]] (target:=M9905) (by rfl) n9905
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
def M9945 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,-2,0,0,4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9945 : R M9945 G := by
  apply branch u v required M9945 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,0,0],[1,1,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9938) (by rfl) n9938
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,1],[1,0,1,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9941) (by rfl) n9941
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9941) (by rfl) n9941
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,2,-1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,-2,1,2,0] (by decide +kernel) (by rfl)
def M9952 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,2,0,-8),(0,0,1,0,0,2,0,-4),(0,0,0,1,0,2,0,-6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,4,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n9952 : R M9952 G := by
  apply branch u v required M9952 false P51
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0,-1],[2,0,-1,0,2,2,0,-2],[1,0,-1,1,1,1,0,-1],[1,0,-1,0,2,1,0,-1],[0,0,0,0,0,1,0,0],[2,0,-2,0,2,2,1,-2],[1,0,-1,0,1,1,0,0],[1,0,-1,0,1,1,0,-1]] (target:=M9951) (by rfl) n9951
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
def M9978 : List V := [(1,0,0,0,0,-4,0,6),(0,1,0,0,0,-6,0,8),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,-4,0,8),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9978 : R M9978 G := by
  apply branch u v required M9978 false P54
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,0,0],[-3,0,1,0,-3,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,0,-1,0,0],[2,0,0,0,2,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M9974) (by rfl) n9974
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,-1] (by decide +kernel) (by rfl)
def M9992 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n9992 : R M9992 G := by
  apply branch u v required M9992 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9989) (by rfl) n9989
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,1,0,1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9990) (by rfl) n9990
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M10023 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,-2,0)]
theorem n10023 : R M10023 G := by
  apply branch u v required M10023 false P42
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,1,0,1,0,0],[0,0,0,0,0,1,0],[-1,1,-1,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M10021) (by rfl) n10021
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,-1],[-1,1,1,-1,0,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,-1],[-2,2,0,-2,0,-1,-1],[-2,2,0,-2,0,-1,-2]] (target:=M9843) (by rfl) n9843
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M10028 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-4)]
theorem n10028 : R M10028 G := by
  apply branch u v required M10028 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0,-1],[1,0,0,0,1,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,1,0,-1],[2,0,-2,0,2,1,1,-2],[2,0,-2,0,2,1,0,-1],[2,0,-2,0,2,1,0,-2]] (target:=M10027) (by rfl) n10027
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M10035 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0)]
theorem n10035 : R M10035 G := by
  apply branch u v required M10035 false P8
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,0,-1,1,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,1,0,-1,0,0,1]] (target:=M10034) (by rfl) n10034
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,2,0,0] (by decide +kernel) (by rfl)
def M10044 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n10044 : R M10044 G := by
  apply branch u v required M10044 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[2,2,0,0,0,-2,0,1],[1,1,0,0,0,-1,0,0]] (target:=M10041) (by rfl) n10041
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M10072 : List V := [(1,0,0,0,0,-4,2,4),(0,1,0,0,0,-6,2,6),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,4,2,-8),(0,0,0,0,0,0,4,-4)]
theorem n10072 : R M10072 G := by
  apply branch u v required M10072 false P73
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[-2,-2,1,0,0,0,2],[-1,-1,0,1,0,0,1],[-1,-1,0,0,1,0,1],[1,1,0,0,0,1,-1],[-1,-1,0,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M10068) (by rfl) n10068
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,0,3,0,1],[3,-3,1,0,3,0,1],[1,-1,0,1,1,0,0],[2,-2,0,0,3,0,1],[-3,3,0,0,-3,1,-2],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,0,-1]] (target:=M10071) (by rfl) n10071
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
def M10108 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,8,-8)]
theorem n10108 : R M10108 G := by
  apply branch u v required M10108 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[2,2,0,0,0,-2,1,0],[2,2,0,0,0,-2,0,1],[1,1,0,0,0,-1,0,0]] (target:=M10105) (by rfl) n10105
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M10154 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,4,-8)]
theorem n10154 : R M10154 G := by
  apply branch u v required M10154 false P28
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[2,2,0,0,0,-1,0],[2,2,0,0,0,-2,1],[1,1,0,0,0,-1,0]] (target:=M10145) (by rfl) n10145
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[2,0,2,0,1,-2,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-2,1],[-1,0,-1,0,0,1,0]] (target:=M10149) (by rfl) n10149
  · exact castRows u v required _ [[-1,1,0,-1,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-2,0,0,-2,1,2,-2],[-1,0,0,-1,0,2,-1],[-2,0,0,-2,0,2,-1],[1,0,0,1,0,-1,1]] (target:=M10152) (by rfl) n10152
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[2,-2,2,0,1,0,0],[1,-1,1,0,0,1,0],[2,-2,2,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M10152) (by rfl) n10152
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-2,2,0,-2,1,0,-2],[-1,1,0,-1,0,1,-1],[-2,2,0,-2,0,0,-1],[1,-1,0,1,0,0,1]] (target:=M10149) (by rfl) n10149
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M10170 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,2,-2)]
theorem n10170 : R M10170 G := by
  apply branch u v required M10170 false P99
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M10161) (by rfl) n10161
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,-1],[2,0,0,2,1,-1,-1],[1,0,0,1,0,0,0],[2,0,0,2,0,-1,0],[-2,0,0,-2,0,1,1]] (target:=M10164) (by rfl) n10164
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M10199 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,0,2),(0,0,0,1,0,-2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,2,-2)]
theorem n10199 : R M10199 G := by
  apply branch u v required M10199 false P75
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,-1,1,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M10193) (by rfl) n10193
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,-1,1],[0,0,1,0,0,0,0],[1,0,0,1,1,0,-1],[-2,0,0,0,-1,-1,2],[-1,0,0,0,-1,0,1],[-2,0,0,0,-2,-1,2],[0,0,0,0,0,0,1]] (target:=M10197) (by rfl) n10197
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M10208 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,4,0,0,0),(0,0,0,1,4,2,0,0),(0,0,0,0,6,2,0,-2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n10208 : R M10208 G := by
  apply branch u v required M10208 false P65
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,-1,0,0,1,1,0],[0,0,0,0,0,0,1,0],[-1,0,-1,0,0,0,1,1],[-1,0,-1,0,0,0,1,0]] (target:=M10202) (by rfl) n10202
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,-2,-1,0,0,1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,1,0,1,0,-1],[0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,0,0],[1,-1,0,1,0,0,0,-1]] (target:=M10202) (by rfl) n10202
  · exact castRows u v required _ [[2,-1,0,0,2,-1,0,-2],[0,0,1,0,0,0,0,0],[1,-1,0,1,1,-1,0,-1],[1,-1,0,0,2,-1,0,-1],[1,-1,0,0,1,0,0,-1],[0,0,0,0,0,0,1,0],[3,-3,0,0,3,-1,-1,-2],[3,-3,0,0,3,-1,-1,-3]] (target:=M10205) (by rfl) n10205
  · exact castRows u v required _ [[2,1,-2,2,0,-1,2,0],[0,0,1,0,0,0,0,0],[1,0,-1,2,0,-1,1,0],[1,0,-1,1,1,-1,1,0],[1,0,-1,1,0,0,1,0],[0,0,0,0,0,0,1,0],[3,0,-3,3,0,-1,2,1],[3,0,-3,3,0,-1,2,0]] (target:=M10205) (by rfl) n10205
  · exact castRows u v required _ [[1,1,-1,0,1,-1,1,0],[0,0,1,0,0,0,0,0],[2,0,-2,1,2,-2,1,0],[2,0,-2,0,3,-2,1,0],[2,0,-2,0,2,-1,1,0],[0,0,0,0,0,0,1,0],[3,0,-3,0,3,-2,1,1],[3,0,-3,0,3,-2,1,0]] (target:=M10207) (by rfl) n10207
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-3,2,0,-1,0] (by decide +kernel) (by rfl)
def M10229 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,8,-10),(0,0,0,0,0,0,12,-12)]
theorem n10229 : R M10229 G := by
  exact symmetry u v required M10229 M3479 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-1,0],[0,0,1,0,0,-1,0],[0,0,0,1,0,0,0],[0,1,0,0,0,1,-1],[0,0,0,0,1,-2,1],[0,0,0,0,0,-4,3],[0,0,0,0,0,-3,2]] (by rfl) n3479
def M10255 : List V := [(1,0,0,0,0,12,0,-4),(0,1,0,0,0,14,0,-6),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,6,0,-2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,16,0,-6)]
theorem n10255 : R M10255 G := by
  apply branch u v required M10255 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1],[-1,1,1,0,-1,0,-1],[-4,4,0,1,-4,0,-1],[-3,3,0,0,-2,0,-1],[-3,3,0,0,-3,1,-1],[-1,1,0,0,-1,0,0],[-4,4,0,0,-4,0,-1]] (target:=M10254) (by rfl) n10254
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M10265 : List V := [(1,0,0,0,0,10,0,0),(0,1,0,0,0,12,0,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,14,0,0),(0,0,0,0,0,0,0,2)]
theorem n10265 : R M10265 G := by
  apply branch u v required M10265 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [10,9,0,0,0,0,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-15,-1,0,0,-15,0,5,-15] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-6,7,-6,0,0,0,1,0],[-3,3,-2,0,0,0,0,0],[-4,4,-4,1,0,0,1,0],[-1,1,-1,0,1,0,0,0],[-1,1,-1,0,0,1,0,0],[-3,3,-3,0,0,0,1,0],[-7,7,-7,0,0,0,2,0],[0,0,0,0,0,0,0,1]] (target:=M10261) (by rfl) n10261
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [15,-16,0,0,15,0,5,15] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,-4,4,0,4,1,0],[2,0,-1,2,0,2,0,0],[5,0,-5,6,0,5,2,0],[3,0,-3,3,1,3,1,0],[3,0,-3,3,0,4,1,0],[2,0,-2,2,0,2,1,0],[7,0,-7,7,0,7,3,0],[0,0,0,0,0,0,0,1]] (target:=M10264) (by rfl) n10264
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M10280 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n10280 : R M10280 G := by
  apply branch u v required M10280 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,1,-1],[1,-1,0,2,0,1,-1],[1,-1,0,1,1,1,-1],[0,0,0,0,0,1,0],[1,-1,0,1,0,1,0],[2,-2,0,2,0,2,-1]] (target:=M10277) (by rfl) n10277
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M10332 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,2),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,4)]
theorem n10332 : R M10332 G := by
  exact symmetry u v required M10332 M7264 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-2,1,1,0],[-1,0,1,0,-1,0,1,0],[-1,0,0,1,-1,1,0,-1],[-1,1,0,0,-3,1,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-3,1,1,0],[0,0,0,0,-4,1,1,1],[0,0,0,0,-2,2,0,-1]] (by rfl) n7264
def M10392 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,10),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,0,12)]
theorem n10392 : R M10392 G := by
  apply branch u v required M10392 false P91
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,0,1,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M10389) (by rfl) n10389
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,1,-1,-1,0,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,0,0,1,1,0,0],[0,0,0,0,0,0,0,1]] (target:=M10391) (by rfl) n10391
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,0,4,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,-4,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,0,1,1,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,1,-1,-1,1,1],[0,0,0,0,0,0,0,1]] (target:=M10391) (by rfl) n10391
def M10442 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4)]
theorem n10442 : R M10442 G := by
  apply branch u v required M10442 false P39
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[0,0,0,1,0,0,0],[-2,0,0,0,-1,1,0],[-1,0,0,0,-1,1,0],[0,0,0,0,0,0,1],[-2,0,0,0,-2,1,0]] (target:=M10440) (by rfl) n10440
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M10478 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,12,-14),(0,0,0,0,0,0,14,-14)]
theorem n10478 : R M10478 G := by
  apply branch u v required M10478 false P28
  apply ten
  · exact castRows u v required _ [[3,4,0,0,0,-3,0,0],[4,4,1,0,0,-4,0,0],[2,2,0,1,0,-2,0,0],[0,0,0,0,1,0,0,0],[4,4,0,0,0,-3,0,0],[6,6,0,0,0,-6,1,0],[6,6,0,0,0,-6,0,1],[7,7,0,0,0,-7,0,1]] (target:=M10473) (by rfl) n10473
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,0,0],[-4,4,-3,0,0,0,0,0],[-2,2,-2,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-4,4,-4,0,0,1,0,0],[-6,6,-6,0,0,0,1,0],[-6,6,-6,0,0,0,0,1],[-7,7,-7,0,0,0,0,1]] (target:=M10477) (by rfl) n10477
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,-3,4] (by decide +kernel) (by rfl)
def M10486 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,4,4,-6),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,4,6,-12),(0,0,0,0,0,6,10,-16)]
theorem n10486 : R M10486 G := by
  apply branch u v required M10486 false P16
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,3,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,0,0,-3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [5,-4,-1,5,0,5,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-5,1,4,-5,0,-5,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,-1],[-1,0,2,0,-1,0,-1],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,1],[-1,0,1,0,-1,1,-1],[-2,0,2,0,-2,0,-1],[1,0,-1,0,1,0,1]] (target:=M10484) (by rfl) n10484
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M10509 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,-6,2),(0,0,0,0,2,6,-6,2),(0,0,0,0,0,8,-8,4)]
theorem n10509 : R M10509 G := by
  apply branch u v required M10509 false P59
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[2,0,3,0,0,0,-2],[1,0,1,1,0,0,-1],[3,0,3,0,1,0,-3],[3,0,3,0,0,1,-3],[3,0,3,0,0,0,-2],[4,0,4,0,0,0,-3]] (target:=M10502) (by rfl) n10502
  · exact castRows u v required _ [[2,1,0,2,0,0,-1],[1,0,1,1,0,0,-1],[0,0,0,1,0,0,0],[1,0,0,1,1,0,-1],[1,0,0,1,0,1,-1],[3,0,0,3,0,0,-1],[2,0,0,2,0,0,-1]] (target:=M10505) (by rfl) n10505
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M10531 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,0,0,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n10531 : R M10531 G := by
  apply branch u v required M10531 false P28
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,0],[2,2,1,0,0,-2,0,0],[1,1,0,1,0,-1,0,0],[0,0,0,0,1,0,0,0],[2,2,0,0,0,-1,0,0],[3,3,0,0,0,-2,1,0],[3,3,0,0,0,-2,0,1],[3,3,0,0,0,-2,0,0]] (target:=M10528) (by rfl) n10528
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-10,1,-1,10,-10,-3,10,-15] (by decide +kernel) (by rfl)
def M10540 : List V := [(1,0,0,0,0,4,-8,6),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,4,-6,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-12,6)]
theorem n10540 : R M10540 G := by
  apply branch u v required M10540 false P7
  apply ten
  · exact castRows u v required _ [[-2,-1,0,0,0,0,0],[-1,-1,1,0,0,0,0],[-2,-2,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0],[-2,-2,0,0,0,0,1],[-3,-3,0,0,0,0,1]] (target:=M10535) (by rfl) n10535
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1],[2,-2,3,0,0,2,-1],[1,-1,1,1,0,1,-1],[0,0,0,0,1,0,0],[2,-2,2,0,0,3,-1],[1,-1,1,0,0,1,0],[3,-3,3,0,0,3,-1]] (target:=M10537) (by rfl) n10537
  · exact castRows u v required _ [[1,0,0,1,0,0,-1],[2,-2,1,2,0,0,-1],[1,-1,0,2,0,0,-1],[0,0,0,0,1,0,0],[2,-2,0,2,0,1,-1],[1,-1,0,1,0,0,0],[3,-3,0,3,0,0,-1]] (target:=M10539) (by rfl) n10539
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,-2],[-1,0,1,1,-1,0,-1],[-2,0,0,3,-2,0,-2],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,-1],[-2,0,0,2,-2,0,-1],[-3,0,0,3,-3,0,-2]] (target:=M10535) (by rfl) n10535
def M10570 : List V := [(1,0,0,0,0,6,-6,-2),(0,1,0,0,0,4,-4,-2),(0,0,1,0,0,6,-4,-4),(0,0,0,1,0,2,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,8,-8,-4)]
theorem n10570 : R M10570 G := by
  apply branch u v required M10570 false P59
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,1,-2],[2,2,1,0,0,2,-3],[1,1,0,1,0,1,-2],[3,3,0,0,1,3,-4],[3,3,0,0,0,4,-4],[1,1,0,0,0,1,-1],[4,4,0,0,0,4,-5]] (target:=M10565) (by rfl) n10565
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,0,-3],[2,0,1,2,0,0,-2],[2,0,0,3,0,0,-2],[1,0,0,1,1,0,-1],[1,0,0,1,0,1,-1],[4,0,0,4,0,0,-3],[1,0,0,1,0,0,-1]] (target:=M10568) (by rfl) n10568
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M10592 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,0,2)]
theorem n10592 : R M10592 G := by
  apply branch u v required M10592 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]] (target:=M10591) (by rfl) n10591
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M10686 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,2,-2,0),(0,0,0,0,0,4,-4,4)]
theorem n10686 : R M10686 G := by
  apply branch u v required M10686 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,-3,0,3,1,-2],[1,0,0,0,1,0,-1],[2,0,-2,1,2,1,-2],[2,0,-2,0,3,1,-2],[1,0,-1,0,1,1,-1],[2,0,-2,0,2,1,-1],[4,0,-4,0,4,2,-3]] (target:=M10681) (by rfl) n10681
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,0,0,1,0],[-2,0,0,2,-2,0,1],[1,0,0,-1,1,0,0]] (target:=M10685) (by rfl) n10685
def M10742 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n10742 : R M10742 G := by
  apply branch u v required M10742 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,-1,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[2,2,0,0,0,-2,1,1],[1,1,0,0,0,-1,0,1],[2,2,0,0,0,-2,0,1]] (target:=M10739) (by rfl) n10739
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M10758 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,4,0,4,-8),(0,0,0,0,0,2,0,-2)]
theorem n10758 : R M10758 G := by
  apply branch u v required M10758 false P61
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1],[-1,0,0,0,0,0,1],[-2,0,-2,1,0,1,2],[-2,0,-2,0,1,1,2],[-1,0,-1,0,0,1,1],[0,0,0,0,0,0,1],[-2,0,-2,0,0,1,2]] (target:=M10752) (by rfl) n10752
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[-2,2,-2,1,0,0,0],[-3,3,-3,0,1,0,0],[4,-4,4,0,0,1,0],[1,-1,1,0,0,0,1],[1,-1,1,0,0,0,0]] (target:=M10756) (by rfl) n10756
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M10781 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n10781 : R M10781 G := by
  exact symmetry u v required M10781 M10779 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-2],[0,0,0,0,0,1,-2],[0,0,0,0,0,0,-1]] (by rfl) n10779
def M10794 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,2,-6),(0,0,1,0,0,4,2,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,2,-6),(0,0,0,0,0,8,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n10794 : R M10794 G := by
  apply branch u v required M10794 false P79
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[3,3,1,0,0,3,-3,-2],[1,1,0,1,0,1,-1,-1],[2,2,0,0,1,2,-2,-1],[3,3,0,0,0,4,-3,-2],[3,3,0,0,0,3,-2,-2],[1,1,0,0,0,1,-1,0],[2,2,0,0,0,2,-2,-1]] (target:=M10792) (by rfl) n10792
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [3,0,0,2,0,0,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M10804 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n10804 : R M10804 G := by
  apply branch u v required M10804 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,1,0],[-1,0,1,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,0,-1,1,0]] (target:=M10803) (by rfl) n10803
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
#print axioms n9548
end Sun34.PaperC.Five
