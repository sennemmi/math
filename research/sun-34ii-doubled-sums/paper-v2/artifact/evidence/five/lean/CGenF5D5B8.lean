import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8758 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,-2,2),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,0)]
theorem n8758 : R M8758 G := by
  apply branch u v required M8758 false P63
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,1,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,1,0],[1,0,1,0,0,1,-1]] (target:=M8751) (by rfl) n8751
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,1,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,0,1,0,0],[1,0,0,0,1,0,-1]] (target:=M8755) (by rfl) n8755
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M8751) (by rfl) n8751
def M8775 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n8775 : R M8775 G := by
  exact symmetry u v required M8775 M2202 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n2202
def M8783 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n8783 : R M8783 G := by
  apply branch u v required M8783 false P44
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M8779) (by rfl) n8779
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M8781) (by rfl) n8781
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,-1],[1,0,-1,1,0,0,0],[2,0,-2,2,0,0,-1]] (target:=M8781) (by rfl) n8781
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8795 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8795 : R M8795 G := by
  apply branch u v required M8795 false P81
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1],[2,0,-1,2,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,-1],[1,0,-1,1,0,0,0],[2,0,-2,2,0,0,-1]] (target:=M8087) (by rfl) n8087
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1],[2,0,-1,0,2,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,-1],[1,0,-1,0,1,0,0],[2,0,-2,0,2,0,-1]] (target:=M8794) (by rfl) n8794
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8807 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,2,-6,0),(0,0,0,0,0,4,-6,0),(0,0,0,0,0,0,0,2)]
theorem n8807 : R M8807 G := by
  apply branch u v required M8807 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,0,1],[-1,1,0,0,0,-1,0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,-1,0,0,0,0,1],[-1,1,-1,0,0,-1,1,1],[-2,2,-2,0,0,-2,1,2],[0,0,0,0,0,0,0,1]] (target:=M2733) (by rfl) n2733
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,-3,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M8829 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-6)]
theorem n8829 : R M8829 G := by
  apply branch u v required M8829 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,-4,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,0,-1,0,-1,1],[-2,2,0,1,-2,0,-2,2],[-3,3,0,0,-2,0,-3,3],[-4,4,0,0,-4,1,-4,5],[-1,1,0,0,-1,0,0,1],[-3,3,0,0,-3,0,-3,4],[-4,4,0,0,-4,0,-4,5]] (target:=M5453) (by rfl) n5453
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,-4,0,4,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,-2,1] (by decide +kernel) (by rfl)
def M8861 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,0,-2)]
theorem n8861 : R M8861 G := by
  apply branch u v required M8861 false P88
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[0,0,1,0,0,0,0],[-2,0,-2,1,0,0,0],[-2,0,-2,0,1,0,0],[2,0,2,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M8855) (by rfl) n8855
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,-1,1,0,0],[1,0,0,1,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,0,0]] (target:=M8858) (by rfl) n8858
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,0],[0,0,1,0,0,0,0],[2,0,0,-1,2,2,0],[2,0,0,-2,3,2,0],[-2,0,0,2,-2,-1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,-1,0]] (target:=M8855) (by rfl) n8855
def M8877 : List V := [(1,0,0,0,0,2,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n8877 : R M8877 G := by
  apply branch u v required M8877 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8871) (by rfl) n8871
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,0],[0,0,0,0,0,1]] (target:=M8875) (by rfl) n8875
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8876) (by rfl) n8876
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8914 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,12,-6),(0,0,1,0,0,0,16,-6),(0,0,0,1,0,0,18,-8),(0,0,0,0,2,0,16,-6),(0,0,0,0,0,2,10,-4),(0,0,0,0,0,0,20,-8)]
theorem n8914 : R M8914 G := by
  apply branch u v required M8914 false P75
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,-1,1,0,1,1,0,-2],[1,-1,0,1,1,1,0,-2],[1,-1,0,0,2,1,0,-2],[1,-1,0,0,1,2,0,-2],[1,-1,0,0,1,1,1,-2],[-1,1,0,0,-1,-1,0,2]] (target:=M8912) (by rfl) n8912
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,-1,0,1] (by decide +kernel) (by rfl)
def M8939 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,-2,0,-2),(0,0,0,1,0,-2,0,-4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,0,2,0)]
theorem n8939 : R M8939 G := by
  apply branch u v required M8939 false P51
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,1],[1,0,1,0,1,0,1],[0,0,0,0,0,1,0],[1,0,1,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M8935) (by rfl) n8935
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M8948 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,18),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n8948 : R M8948 G := by
  apply branch u v required M8948 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,1,0,-1,0,1,-1],[1,0,0,2,0,-1,0,1,-1],[0,0,0,0,1,0,0,0,0],[1,0,0,1,0,0,0,1,-1],[0,0,0,0,0,0,1,0,0],[1,0,0,1,0,-1,0,2,-1],[-1,0,0,-1,0,1,0,-1,1]] (target:=M8947) (by rfl) n8947
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,-3,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,5,-6,0,0,6,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,0,3,-3] (by decide +kernel) (by rfl)
def M8979 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n8979 : R M8979 G := by
  apply branch u v required M8979 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[1,1,1,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,-1,0,0,0,1,-1]] (target:=M8973) (by rfl) n8973
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0],[3,0,1,3,0,-3,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[0,0,0,0,0,0,1],[-1,0,0,-1,0,1,0]] (target:=M8976) (by rfl) n8976
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M8973) (by rfl) n8973
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M8995 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n8995 : R M8995 G := by
  apply branch u v required M8995 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,4,0,-4,0,0],[3,0,1,3,0,-3,0,0],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[1,0,0,1,0,0,0,0],[5,0,0,5,0,-5,1,1],[4,0,0,4,0,-4,0,1],[5,0,0,5,0,-5,0,1]] (target:=M8992) (by rfl) n8992
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M9002 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n9002 : R M9002 G := by
  apply branch u v required M9002 false P43
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,4,0,0,-4,0,1],[0,0,1,0,0,0,0,0],[3,0,3,1,0,-3,0,1],[1,0,1,0,1,-1,0,0],[1,0,1,0,0,0,0,0],[1,0,1,0,0,-1,1,0],[2,0,2,0,0,-2,0,1],[5,0,5,0,0,-5,0,2]] (target:=M8999) (by rfl) n8999
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,-5,-1,6,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,3,-3] (by decide +kernel) (by rfl)
def M9017 : List V := [(1,0,0,0,0,-2,0,0),(0,1,0,0,0,-2,0,-2),(0,0,1,0,0,-4,0,0),(0,0,0,1,0,-4,0,-2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9017 : R M9017 G := by
  apply branch u v required M9017 false P68
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,0],[-1,0,2,-1,0,1,0],[-1,0,1,0,0,1,0],[-1,0,1,-1,1,1,0],[0,0,0,0,0,1,0],[-1,0,1,-1,0,1,0],[0,0,0,0,0,0,1]] (target:=M9016) (by rfl) n9016
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M9042 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,8,-10),(0,0,0,0,0,0,10,-10)]
theorem n9042 : R M9042 G := by
  apply branch u v required M9042 false P66
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1,0],[0,0,1,0,0,0,0,0],[3,0,3,1,0,0,-3,2],[4,0,4,0,1,0,-4,3],[4,0,4,0,0,1,-4,3],[1,0,1,0,0,0,0,0],[1,0,1,0,0,0,-1,1],[5,0,5,0,0,0,-5,4]] (target:=M9038) (by rfl) n9038
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,4,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-1,-8,8,-8,0,4] (by decide +kernel) (by rfl)
def M9052 : List V := [(1,0,0,0,0,4,2,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,2,-8)]
theorem n9052 : R M9052 G := by
  apply branch u v required M9052 false P43
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[0,0,1,0,0,0,0],[-2,0,-2,1,0,2,-1],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[-1,0,-1,0,0,1,0],[3,0,3,0,0,-3,1]] (target:=M9047) (by rfl) n9047
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M9114 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,-4)]
theorem n9114 : R M9114 G := by
  apply branch u v required M9114 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,1,0,1,0,-1],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M9077) (by rfl) n9077
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[-2,0,-2,0,0,1]] (target:=M9091) (by rfl) n9091
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1],[0,0,1,0,0,0],[1,0,0,1,1,-1],[0,0,0,0,1,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M9098) (by rfl) n9098
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M9098) (by rfl) n9098
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[1,-1,0,1,1,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M9091) (by rfl) n9091
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,0,1,0]] (target:=M9113) (by rfl) n9113
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M9188 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0)]
theorem n9188 : R M9188 G := by
  apply branch u v required M9188 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[-2,0,0,-2,0,1]] (target:=M9165) (by rfl) n9165
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,0]] (target:=M9167) (by rfl) n9167
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,1]] (target:=M9175) (by rfl) n9175
  · exact castRows u v required _ [[1,1,-1,0,1,-1],[0,0,1,0,0,0],[1,0,-1,1,1,-1],[0,0,0,0,1,0],[1,0,-1,0,1,0],[2,0,-2,0,2,-1]] (target:=M9185) (by rfl) n9185
  · exact castRows u v required _ [[1,1,0,-1,1,0],[0,0,1,0,0,0],[1,0,0,0,1,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[2,0,0,-2,2,1]] (target:=M9187) (by rfl) n9187
def M9213 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,8,-8)]
theorem n9213 : R M9213 G := by
  apply branch u v required M9213 false P49
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,0],[1,1,0,0,1,-1,0],[2,2,0,0,0,-1,0],[2,2,0,0,0,-2,1],[1,1,0,0,0,-1,0]] (target:=M9201) (by rfl) n9201
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1],[0,0,1,0,0,0,0],[-2,2,0,-1,0,0,-1],[-3,3,0,-3,1,0,-1],[-1,1,0,-1,0,1,-1],[-1,1,0,-1,0,0,0],[-4,4,0,-4,0,0,-1]] (target:=M9204) (by rfl) n9204
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9210) (by rfl) n9210
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M9214 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n9214 : R M9214 G := by
  exact symmetry u v required M9214 M7976 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,1,0,-1,0],[0,1,0,0,0,0],[0,0,0,1,-2,1],[0,0,0,0,-2,1],[0,0,0,0,-1,1]] (by rfl) n7976
def M9265 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-8),(0,0,0,0,0,0,2,0)]
theorem n9265 : R M9265 G := by
  apply branch u v required M9265 false P22
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,1,0,1,1,0],[0,0,0,0,0,0,0,1],[1,-1,0,1,0,1,0,0]] (target:=M2454) (by rfl) n2454
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,1,-1,0] (by decide +kernel) (by rfl)
def M9326 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n9326 : R M9326 G := by
  apply branch u v required M9326 false P27
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,-1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,1,-1,0,0,0],[-1,0,0,1,-1,0,-1,1],[-1,0,0,1,-1,0,-1,0]] (target:=M9325) (by rfl) n9325
def M9328 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9328 : R M9328 G := by
  exact symmetry u v required M9328 M7153 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,1,0,-1],[-1,0,0,1,-1,0,3],[-1,1,0,0,0,0,1],[-1,0,1,0,-1,0,2],[0,0,0,0,-1,0,1],[0,0,0,0,0,0,-1],[0,0,0,0,1,1,-3]] (by rfl) n7153
def M9353 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,2,0,0,2),(0,0,0,0,4,-2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9353 : R M9353 G := by
  apply branch u v required M9353 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,0,1,-1,0],[1,0,0,-1,2,-1,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-1,0],[0,0,0,0,0,0,1]] (target:=M9352) (by rfl) n9352
def M9366 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,0),(0,0,0,1,2,0,0,2),(0,0,0,0,4,-2,0,0),(0,0,0,0,0,0,2,2)]
theorem n9366 : R M9366 G := by
  apply branch u v required M9366 false P64
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,1],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,1],[1,1,0,0,1,-1,1],[1,1,0,0,0,0,1],[2,2,0,0,0,-1,2],[0,0,0,0,0,0,1]] (target:=M9363) (by rfl) n9363
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M9382 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,2,0,-2,0),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,0,2)]
theorem n9382 : R M9382 G := by
  apply branch u v required M9382 false P64
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,-1,0],[-1,0,0,1,0,-1,0],[-1,0,0,1,-1,0,0],[0,0,0,0,0,0,1],[-2,0,0,2,-2,-1,0]] (target:=M9381) (by rfl) n9381
def M9393 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,-2),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,0,2)]
theorem n9393 : R M9393 G := by
  apply branch u v required M9393 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,-1],[-2,0,0,2,-1,0,-2],[-2,0,0,2,-2,1,-2],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,-1]] (target:=M9392) (by rfl) n9392
def M9401 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,2,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,2,8),(0,0,0,0,0,0,4,10)]
theorem n9401 : R M9401 G := by
  apply branch u v required M9401 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,2,0,1],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,1,0,0],[-1,0,1,0,0,1,0,0],[0,0,0,0,0,1,0,0],[-1,0,1,0,-1,1,1,0],[1,0,-1,0,1,-1,0,0],[-2,0,2,0,-2,2,0,1]] (target:=M9400) (by rfl) n9400
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
def M9422 : List V := [(1,0,0,0,0,8,-4,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,4,-2,2),(0,0,0,1,0,6,-4,2),(0,0,0,0,2,4,-4,0),(0,0,0,0,0,12,-8,2)]
theorem n9422 : R M9422 G := by
  apply branch u v required M9422 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,-2,0],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,0],[2,0,0,2,1,-2,0],[2,0,0,2,0,-1,0],[4,0,0,4,0,-4,1],[1,0,0,1,0,-1,0]] (target:=M9416) (by rfl) n9416
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,0],[-2,0,0,2,-1,0,0],[-2,0,0,2,-2,1,0],[-4,0,0,4,-4,0,1],[-1,0,0,1,-1,0,0]] (target:=M9421) (by rfl) n9421
def M9441 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n9441 : R M9441 G := by
  apply branch u v required M9441 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,1],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,1],[-1,1,-1,0,1,-1,1],[-1,1,-1,0,0,0,1],[0,0,0,0,0,0,1],[-2,2,-2,0,0,-1,2]] (target:=M9439) (by rfl) n9439
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M9446 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,6)]
theorem n9446 : R M9446 G := by
  apply branch u v required M9446 false P79
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,2,1],[0,0,1,0,0,0,0,0],[1,0,0,0,1,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,0,-1,1,0,1,1],[2,0,0,-2,2,0,2,1]] (target:=M9325) (by rfl) n9325
def M9508 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,2,0,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,0,2,0)]
theorem n9508 : R M9508 G := by
  apply branch u v required M9508 false P30
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M9506) (by rfl) n9506
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M9525 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,2,2,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,0,4,-6)]
theorem n9525 : R M9525 G := by
  apply branch u v required M9525 false P92
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,0,-1],[1,1,0,0,1,0,-1],[2,2,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M9524) (by rfl) n9524
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-4,0,4,-4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
def M9560 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,-2,6),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,2,-4)]
theorem n9560 : R M9560 G := by
  apply branch u v required M9560 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,-1,1,-1,1],[-1,0,0,-1,0,0,1],[0,0,0,0,0,0,1],[-1,0,0,-1,0,-1,1]] (target:=M9557) (by rfl) n9557
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,0],[-1,1,0,-1,0,0,0],[1,-1,0,1,0,1,1],[-1,1,0,-1,0,-1,0]] (target:=M9558) (by rfl) n9558
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M9616 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n9616 : R M9616 G := by
  apply branch u v required M9616 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,2,-1,0,0,0],[-1,0,0,1,0,0,0,0],[-1,0,0,1,-1,1,0,0],[-1,0,0,1,-1,0,1,0],[-2,0,0,2,-2,0,1,1],[-2,0,0,2,-2,0,1,0]] (target:=M2619) (by rfl) n2619
def M9635 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4)]
theorem n9635 : R M9635 G := by
  apply branch u v required M9635 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[1,0,0,0,1,-1,0]] (target:=M9634) (by rfl) n9634
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M9640 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,10)]
theorem n9640 : R M9640 G := by
  apply branch u v required M9640 false P40
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,-2,1],[0,0,1,0,0,0,0,0],[-1,1,0,1,-1,0,-1,0],[-2,2,0,0,-1,0,-2,1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,0,0,1,0,1,0],[-2,2,0,0,-2,0,-2,1]] (target:=M2454) (by rfl) n2454
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,2,1] (by decide +kernel) (by rfl)
def M9656 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9656 : R M9656 G := by
  apply branch u v required M9656 false P21
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,1,0]] (target:=M9650) (by rfl) n9650
  · exact castRows u v required _ [[1,0,0,1,0,0,1],[1,-1,1,1,0,0,1],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[2,-2,0,2,1,0,2]] (target:=M9651) (by rfl) n9651
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,-1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9652) (by rfl) n9652
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M9666 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9666 : R M9666 G := by
  apply branch u v required M9666 false P102
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,1,0]] (target:=M9658) (by rfl) n9658
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9662) (by rfl) n9662
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M9675 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,-2,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9675 : R M9675 G := by
  apply branch u v required M9675 false P102
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,0],[1,0,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9668) (by rfl) n9668
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,1,0]] (target:=M9671) (by rfl) n9671
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M9726 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2)]
theorem n9726 : R M9726 G := by
  apply branch u v required M9726 false P49
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[1,-1,2,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,1,0,1,0,0],[-1,1,-1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9722) (by rfl) n9722
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M9738 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n9738 : R M9738 G := by
  apply branch u v required M9738 false P105
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,0,1]] (target:=M9731) (by rfl) n9731
  · exact castRows u v required _ [[2,1,0,2,0,0,0],[1,0,1,1,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,0,0],[-2,0,0,-2,0,1,0],[-1,0,0,-1,0,0,1],[-1,0,0,-1,0,0,0]] (target:=M9735) (by rfl) n9735
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M9769 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n9769 : R M9769 G := by
  apply branch u v required M9769 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,1,0,1,0,-1],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M9759) (by rfl) n9759
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M9765) (by rfl) n9765
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M9768) (by rfl) n9768
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
def M9780 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9780 : R M9780 G := by
  apply branch u v required M9780 false P84
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1],[-1,0,0,0,0,0,1],[-2,0,-2,1,0,1,2],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,1],[-2,0,-2,0,0,1,2],[0,0,0,0,0,0,1]] (target:=M9776) (by rfl) n9776
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,1,0] (by decide +kernel) (by rfl)
def M9795 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,0,-4)]
theorem n9795 : R M9795 G := by
  apply branch u v required M9795 false P30
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[0,0,0,0,0,0,1],[2,0,0,0,2,-1,0]] (target:=M9793) (by rfl) n9793
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M9799 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,2,-4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,0),(0,0,0,0,0,0,0,2)]
theorem n9799 : R M9799 G := by
  exact symmetry u v required M9799 M7011 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n7011
def M9810 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0)]
theorem n9810 : R M9810 G := by
  apply branch u v required M9810 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[-2,-2,0,1,0,1],[0,0,0,0,1,0],[-1,-1,0,0,0,1],[-2,-2,0,0,0,1]] (target:=M9229) (by rfl) n9229
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M9806) (by rfl) n9806
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,0],[1,-1,1,0,1,0],[-2,2,-2,0,0,1],[-1,1,-1,0,0,0]] (target:=M9781) (by rfl) n9781
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,0,1,1],[1,-1,0,1,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,1]] (target:=M9806) (by rfl) n9806
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[-1,0,2,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,1,0,1],[2,0,-2,2,0,1]] (target:=M9808) (by rfl) n9808
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[1,0,1,-1,1,0],[2,0,0,-1,2,1],[0,0,0,0,1,0],[1,0,0,-1,1,1],[2,0,0,-2,2,1]] (target:=M9229) (by rfl) n9229
#print axioms n8758
end Sun34.PaperC.Five
