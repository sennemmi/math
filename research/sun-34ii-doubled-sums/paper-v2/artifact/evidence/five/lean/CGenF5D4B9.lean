import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8613 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,2,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-2)]
theorem n8613 : R M8613 G := by
  apply branch u v required M8613 false P50
  apply ten
  · exact castRows u v required _ [[3,4,0,0,0,-2,-3,1],[2,2,1,0,0,-1,-2,0],[1,1,0,1,0,-1,-1,0],[1,1,0,0,1,-1,-1,0],[1,1,0,0,0,0,-1,0],[4,4,0,0,0,-2,-3,1],[2,2,0,0,0,-1,-2,1],[4,4,0,0,0,-2,-4,1]] (target:=M7151) (by rfl) n7151
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M8633 : List V := [(1,0,0,0,0,6,0,-4),(0,1,0,0,0,8,0,-6),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,10,0,-8),(0,0,0,0,0,0,2,0)]
theorem n8633 : R M8633 G := by
  apply branch u v required M8633 false P19
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,0,0,0],[-3,0,1,0,-3,0,0,0],[-2,0,0,1,-2,0,0,0],[-1,0,0,0,0,0,0,0],[-2,0,0,0,-2,1,0,0],[-4,0,0,0,-4,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M7857) (by rfl) n7857
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
def M8644 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4)]
theorem n8644 : R M8644 G := by
  apply branch u v required M8644 false P8
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,1,0,0,0,0,1]] (target:=M7151) (by rfl) n7151
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8654 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,2,0,0,-2),(0,0,0,0,4,2,0,-4),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n8654 : R M8654 G := by
  apply branch u v required M8654 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,-1,1],[-2,0,3,0,-2,1,-3,2],[-3,0,3,1,-3,1,-4,3],[-1,0,1,0,0,0,-1,1],[-3,0,3,0,-3,2,-4,3],[-2,0,2,0,-2,1,-2,2],[0,0,0,0,0,0,0,1],[-4,0,4,0,-4,2,-5,4]] (target:=M8653) (by rfl) n8653
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,2,-4,0] (by decide +kernel) (by rfl)
def M8672 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,4,0,-6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,2,0,-4),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,6,0,-8),(0,0,0,0,0,0,2,0)]
theorem n8672 : R M8672 G := by
  apply branch u v required M8672 false P8
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,0],[-2,0,1,0,-2,0,0,0],[-3,0,0,1,-3,0,1,0],[-1,0,0,0,0,0,0,0],[-2,0,0,0,-2,1,0,0],[-2,0,0,0,-2,0,1,0],[0,0,0,0,0,0,0,1],[-3,0,0,0,-3,0,1,0]] (target:=M8653) (by rfl) n8653
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8697 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-6)]
theorem n8697 : R M8697 G := by
  apply branch u v required M8697 false P25
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,0,0],[-1,1,1,-1,0,0,0,0],[-3,3,0,-2,0,0,0,0],[0,0,0,0,1,0,0,0],[-2,2,0,-2,0,1,0,0],[-4,4,0,-4,0,0,1,1],[-3,3,0,-3,0,0,0,1],[-4,4,0,-4,0,0,0,1]] (target:=M8600) (by rfl) n8600
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M8722 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n8722 : R M8722 G := by
  exact symmetry u v required M8722 M1502 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,3,0,-2],[0,0,0,1,0,1,0,-1],[0,0,1,0,0,2,0,-2],[0,1,0,0,0,4,0,-3],[0,0,0,0,1,2,0,-2],[0,0,0,0,0,2,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,5,0,-3]] (by rfl) n1502
def M8726 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,4,-6)]
theorem n8726 : R M8726 G := by
  apply branch u v required M8726 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,-1,1,0,-1,0],[1,0,0,0,1,0,-1,0],[0,0,0,0,1,0,0,0],[2,0,0,-2,2,1,-2,1],[2,0,0,-2,2,0,-1,1],[1,0,0,-1,1,0,-1,1],[2,0,0,-2,2,0,-2,1]] (target:=M8725) (by rfl) n8725
def M8751 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,2)]
theorem n8751 : R M8751 G := by
  apply branch u v required M8751 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0,0],[-1,0,1,0,0,0,0,0],[-2,0,2,0,-2,1,0,1],[0,0,0,0,0,0,1,0],[-1,0,1,0,-1,0,0,1],[-2,0,2,0,-2,0,0,1]] (target:=M8750) (by rfl) n8750
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8755 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,4,4),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,2),(0,0,0,0,0,0,6,2)]
theorem n8755 : R M8755 G := by
  apply branch u v required M8755 false P55
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,-3,-1,0,0,-3,3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,-3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,0,0,0,0,0],[-2,0,2,-2,1,0,0,1],[-3,0,3,-3,0,1,0,2],[-2,0,2,-2,0,0,1,1],[-1,0,1,-1,0,0,0,1],[-3,0,3,-3,0,0,0,2]] (target:=M8385) (by rfl) n8385
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,-1,-3,3,0,0,2] (by decide +kernel) (by rfl)
def M8781 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,6,-2)]
theorem n8781 : R M8781 G := by
  apply branch u v required M8781 false P46
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0,-2,2],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,-1,1],[-2,0,2,0,-1,0,-2,2],[-1,0,1,0,-1,1,-1,1],[-1,0,1,0,-1,0,0,1],[-2,0,2,0,-2,0,-2,3],[-3,0,3,0,-3,0,-3,4]] (target:=M1537) (by rfl) n1537
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M8826 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,10,-6)]
theorem n8826 : R M8826 G := by
  apply branch u v required M8826 false P44
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,2,-1,0,0,0],[-2,0,0,2,-1,0,0,0],[-1,0,0,1,-1,1,0,0],[-2,0,0,2,-2,0,1,0],[-3,0,0,3,-3,0,0,1],[-1,0,0,1,-1,0,0,0]] (target:=M8130) (by rfl) n8130
def M8855 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-2)]
theorem n8855 : R M8855 G := by
  apply branch u v required M8855 false P34
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,-1],[-1,0,1,0,-1,1,0,-1],[-2,0,0,1,-2,2,0,-1],[-1,0,0,0,0,1,0,-1],[-1,0,0,0,-1,2,0,-1],[-2,0,0,0,-2,2,1,-1],[-1,0,0,0,-1,1,0,0],[-2,0,0,0,-2,2,0,-1]] (target:=M5336) (by rfl) n5336
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M8875 : List V := [(1,0,0,0,0,2,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n8875 : R M8875 G := by
  apply branch u v required M8875 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8872) (by rfl) n8872
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8876 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n8876 : R M8876 G := by
  exact symmetry u v required M8876 M4313 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n4313
def M8886 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,-4,0)]
theorem n8886 : R M8886 G := by
  apply branch u v required M8886 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,-1,0],[-1,0,0,2,-1,1,-1],[-1,0,0,1,0,1,-1],[2,0,0,-2,2,-1,1],[1,0,0,-1,1,-1,1],[2,0,0,-2,2,-2,1]] (target:=M8885) (by rfl) n8885
def M8894 : List V := [(1,0,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,6,-6)]
theorem n8894 : R M8894 G := by
  exact symmetry u v required M8894 M5149 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,-1,0],[0,1,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,-2,0],[0,0,0,0,-3,1],[0,0,0,0,-1,0]] (by rfl) n5149
def M8900 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,-8,4)]
theorem n8900 : R M8900 G := by
  apply branch u v required M8900 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,-2,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,0,-1,0,0],[1,0,0,1,1,0,-1],[-1,0,0,0,0,0,0],[2,0,0,0,2,1,-1],[1,0,0,0,1,0,0],[2,0,0,0,2,0,-1]] (target:=M8898) (by rfl) n8898
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,-1,0],[-1,0,1,0,0,1,-1],[1,0,-1,1,1,-1,0],[-2,0,2,-2,0,3,-1],[-1,0,1,-1,0,1,0],[-2,0,2,-2,0,2,-1]] (target:=M8898) (by rfl) n8898
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,3,-1,-2,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0],[1,0,0,0,1,0,-1],[1,0,0,-1,2,0,-1],[2,0,0,-2,2,1,-1],[1,0,0,-1,1,0,0],[2,0,0,-2,2,0,-1]] (target:=M8506) (by rfl) n8506
def M8912 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,8,-4),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,-4)]
theorem n8912 : R M8912 G := by
  apply branch u v required M8912 false P103
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,1,0,-1],[1,1,1,0,0,1,0,-1],[1,1,0,1,0,1,0,-1],[2,2,0,0,1,2,0,-2],[1,1,0,0,0,2,0,-1],[0,0,0,0,0,0,1,0],[2,2,0,0,0,2,0,-1],[1,1,0,0,0,1,0,-1]] (target:=M8909) (by rfl) n8909
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M8935 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-8),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8935 : R M8935 G := by
  apply branch u v required M8935 false P14
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,0],[-1,0,1,0,-1,0,0,0],[-1,0,0,1,-1,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,0,-1,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M8934) (by rfl) n8934
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,0,0] (by decide +kernel) (by rfl)
def M8947 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n8947 : R M8947 G := by
  exact symmetry u v required M8947 M1163 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,3,0,-2],[0,0,0,1,0,4,0,-3],[0,0,1,0,0,2,0,-2],[0,1,0,0,0,1,0,-1],[0,0,0,0,1,2,0,-2],[0,0,0,0,0,2,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,5,0,-3]] (by rfl) n1163
def M8976 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-6)]
theorem n8976 : R M8976 G := by
  apply branch u v required M8976 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,-3,-1,0,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,1],[-1,1,0,0,0,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,1],[1,-1,1,0,0,0,0,2],[1,-1,1,0,0,0,0,1]] (target:=M8975) (by rfl) n8975
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,-4,0] (by decide +kernel) (by rfl)
def M8990 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,-6,6),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,-8,4)]
theorem n8990 : R M8990 G := by
  apply branch u v required M8990 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,2,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,2,0,0,1,-1],[1,-1,1,1,0,1,-1],[1,-1,1,0,1,1,-1],[0,0,0,0,0,1,0],[1,-1,1,0,0,1,0],[2,-2,2,0,0,2,-1]] (target:=M8982) (by rfl) n8982
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,1,-1],[-1,0,1,1,-1,1,-1],[-1,0,1,0,0,1,-1],[0,0,0,0,0,1,0],[-1,0,1,0,-1,1,0],[-2,0,2,0,-2,2,-1]] (target:=M8989) (by rfl) n8989
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8992 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n8992 : R M8992 G := by
  apply branch u v required M8992 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-2],[1,0,2,0,0,-1,1,0,-2],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-2],[1,0,1,0,0,-1,1,1,-2],[-1,0,-1,0,0,1,-1,0,2]] (target:=M8975) (by rfl) n8975
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,27,0,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,27,0,0,0,27,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2,1] (by decide +kernel) (by rfl)
def M8999 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n8999 : R M8999 G := by
  apply branch u v required M8999 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,0,-27,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,27,0,-27,27,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,1,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,0,1,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,0,-1,0]] (target:=M1537) (by rfl) n1537
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,-9,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,8,0,0,8,-8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-1,-8,8,0,-8,0,4] (by decide +kernel) (by rfl)
def M9016 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n9016 : R M9016 G := by
  apply branch u v required M9016 false P10
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[-2,0,-2,1,0,0,1,0],[-2,0,-2,0,1,0,1,0],[-1,0,-1,0,0,1,0,0],[-1,0,-1,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-2,0,-2,0,0,0,1,0]] (target:=M9015) (by rfl) n9015
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,1,1] (by decide +kernel) (by rfl)
def M9038 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n9038 : R M9038 G := by
  apply branch u v required M9038 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,1,1,0,-1,1,0,0],[1,0,1,0,1,-1,1,0,0],[1,0,1,0,0,0,1,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,1,-1,0,0]] (target:=M9037) (by rfl) n9037
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,0,-9,9,0,-9,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,0,9,0,0,9,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2,-1] (by decide +kernel) (by rfl)
def M9047 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,10)]
theorem n9047 : R M9047 G := by
  apply branch u v required M9047 false P105
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1,0],[0,0,1,0,0,0,0,0],[1,0,-1,1,1,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,0,0],[-1,0,1,0,-1,0,1,1],[1,0,-1,0,1,0,-1,0]] (target:=M9046) (by rfl) n9046
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M9077 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,0,4)]
theorem n9077 : R M9077 G := by
  apply branch u v required M9077 false P37
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9066) (by rfl) n9066
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M9066) (by rfl) n9066
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,1,0,0,0],[0,0,0,0,0,0,1]] (target:=M9075) (by rfl) n9075
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M9113 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n9113 : R M9113 G := by
  apply branch u v required M9113 false P8
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,0]] (target:=M9112) (by rfl) n9112
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,-1],[0,0,0,0,0,1,0],[1,0,-1,0,1,0,0],[2,0,-2,0,2,0,-1]] (target:=M9110) (by rfl) n9110
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,0,0,1,0],[-1,0,0,1,-1,0,1],[-2,0,0,2,-2,0,1]] (target:=M9110) (by rfl) n9110
def M9161 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n9161 : R M9161 G := by
  apply branch u v required M9161 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9147) (by rfl) n9147
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9160) (by rfl) n9160
def M9165 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,0,-4)]
theorem n9165 : R M9165 G := by
  exact symmetry u v required M9165 M7110 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n7110
def M9167 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,0,-2)]
theorem n9167 : R M9167 G := by
  exact symmetry u v required M9167 M4412 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n4412
def M9185 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n9185 : R M9185 G := by
  apply branch u v required M9185 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M9182) (by rfl) n9182
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,3,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,1,-1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M9184) (by rfl) n9184
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,0,1]] (target:=M9174) (by rfl) n9174
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M9138) (by rfl) n9138
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M9191 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n9191 : R M9191 G := by
  apply branch u v required M9191 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7556) (by rfl) n7556
def M9204 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,8)]
theorem n9204 : R M9204 G := by
  exact symmetry u v required M9204 M368 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,-2,0,0,2],[-1,0,1,-3,0,0,2],[-1,1,0,-1,0,0,1],[0,0,0,-3,0,0,2],[0,0,0,-3,0,1,2],[0,0,0,-3,1,0,2],[0,0,0,-4,0,0,3]] (by rfl) n368
def M9234 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,0,-4,0)]
theorem n9234 : R M9234 G := by
  apply branch u v required M9234 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[0,0,1,0,0,0],[-1,-1,0,1,0,0],[-1,-1,0,0,1,0],[-1,-1,0,0,0,1],[-2,-2,0,0,0,1]] (target:=M9229) (by rfl) n9229
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1],[0,0,1,0,0,0],[-1,0,0,2,-1,-1],[-1,0,0,1,0,-1],[-1,0,0,1,-1,0],[-2,0,0,2,-2,-1]] (target:=M9229) (by rfl) n9229
def M9267 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-8),(0,0,0,0,0,0,4,-6)]
theorem n9267 : R M9267 G := by
  apply branch u v required M9267 false P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,0,2,1,-1,-1],[1,0,-1,0,1,2,-1,-1],[1,0,-1,0,1,1,0,-1],[1,0,-1,0,1,1,-1,0],[2,0,-2,0,2,2,-2,-1]] (target:=M5890) (by rfl) n5890
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0,-1] (by decide +kernel) (by rfl)
def M9301 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,4,-2,-2),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,4,-4,-4)]
theorem n9301 : R M9301 G := by
  apply branch u v required M9301 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0],[0,0,1,0,0,0],[1,-1,0,2,0,0],[1,-1,0,1,1,0],[1,-1,0,1,0,1],[2,-2,0,2,0,1]] (target:=M9285) (by rfl) n9285
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M9294) (by rfl) n9294
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[-1,0,0,2,-1,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-2,0,0,2,-2,1]] (target:=M9300) (by rfl) n9300
def M9325 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n9325 : R M9325 G := by
  exact symmetry u v required M9325 M2538 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-3,0,0,2],[-1,1,0,0,-1,0,0,1],[-1,0,1,0,-2,0,0,1],[-1,0,0,1,-4,0,0,2],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,1,0,1],[0,0,0,0,-5,0,1,1],[0,0,0,0,-5,0,0,2]] (by rfl) n2538
def M9352 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,6,0,-4),(0,0,0,0,0,0,2,0)]
theorem n9352 : R M9352 G := by
  apply branch u v required M9352 false P21
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1,-1,0],[0,0,1,0,0,0,0,0],[2,-2,0,1,2,2,-1,0],[1,-1,0,0,2,1,-1,0],[2,-2,0,0,2,3,-1,0],[1,-1,0,0,1,1,0,0],[0,0,0,0,0,0,0,1],[3,-3,0,0,3,3,-1,0]] (target:=M9351) (by rfl) n9351
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0,-1] (by decide +kernel) (by rfl)
def M9363 : List V := [(1,0,0,0,0,4,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,4,0,4),(0,0,0,0,2,2,0,2),(0,0,0,0,0,6,0,4),(0,0,0,0,0,0,2,2)]
theorem n9363 : R M9363 G := by
  apply branch u v required M9363 false P12
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,2,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,1,0,0],[-2,0,2,0,-1,2,0,0],[-1,0,1,0,-1,2,0,0],[-2,0,2,0,-2,2,1,0],[0,0,0,0,0,0,0,1],[-3,0,3,0,-3,3,1,0]] (target:=M9362) (by rfl) n9362
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M9381 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,4),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,6,4)]
theorem n9381 : R M9381 G := by
  apply branch u v required M9381 false P7
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,-2,0,2,0,0],[0,0,1,0,0,0,0,0],[-2,0,2,-1,0,2,0,0],[-1,0,1,-1,1,1,0,0],[-1,0,1,-1,0,2,0,0],[0,0,0,0,0,0,1,0],[-2,0,2,-2,0,2,0,1],[-3,0,3,-3,0,3,0,1]] (target:=M9380) (by rfl) n9380
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M9392 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,0,0,0),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0)]
theorem n9392 : R M9392 G := by
  apply branch u v required M9392 false P22
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,0],[2,-2,2,1,0,0,0,2],[2,-2,2,0,1,0,0,2],[2,-2,2,0,0,1,0,2],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[3,-3,3,0,0,1,0,3]] (target:=M9351) (by rfl) n9351
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M9400 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9400 : R M9400 G := by
  exact symmetry u v required M9400 M1367 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,-1],[-1,0,1,0,-4,4,0,-2],[-1,0,0,1,-2,2,0,-1],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-3,2,0,-1],[0,0,0,0,-3,2,1,-1],[0,0,0,0,-5,4,0,-2],[0,0,0,0,-5,5,0,-3]] (by rfl) n1367
def M9421 : List V := [(1,0,0,0,0,8,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,4,0,2),(0,0,0,1,0,6,0,2),(0,0,0,0,2,4,0,0),(0,0,0,0,0,12,0,2),(0,0,0,0,0,0,2,0)]
theorem n9421 : R M9421 G := by
  apply branch u v required M9421 false P49
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,2,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,-1,2],[0,0,1,0,0,0,0,0],[4,0,0,-3,4,0,-1,4],[3,0,0,-3,4,0,-1,3],[4,0,0,-4,4,1,-1,4],[1,0,0,-1,1,0,0,1],[0,0,0,0,0,0,0,1],[6,0,0,-6,6,0,-1,6]] (target:=M9351) (by rfl) n9351
def M9439 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,6,-4)]
theorem n9439 : R M9439 G := by
  apply branch u v required M9439 false P21
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,-2,0,-1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0],[0,0,1,0,0,0,0,0],[1,-1,1,1,0,0,1,0],[2,-2,2,0,1,0,2,1],[2,-2,2,0,0,1,2,1],[0,0,0,0,0,0,1,0],[1,-1,1,0,0,0,1,1],[3,-3,3,0,0,0,3,2]] (target:=M9437) (by rfl) n9437
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M9497 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,-2,2,2,0),(0,0,0,0,0,0,0,4)]
theorem n9497 : R M9497 G := by
  apply branch u v required M9497 false P106
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,1,1,0,-1],[1,0,1,0,1,-1],[-1,0,-1,0,0,1],[0,0,0,0,0,1]] (target:=M9470) (by rfl) n9470
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,-1],[1,-1,1,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M9487) (by rfl) n9487
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M9492) (by rfl) n9492
  · exact castRows u v required _ [[1,1,-1,0,1,1],[0,0,1,0,0,0],[-1,0,1,1,-1,-1],[-1,0,1,0,0,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M9496) (by rfl) n9496
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1] (by decide +kernel) (by rfl)
#print axioms n8613
end Sun34.PaperC.Five
