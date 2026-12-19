import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M6766 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n6766 : R M6766 G := by
  exact symmetry u v required M6766 M1807 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n1807
def M6788 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,8,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n6788 : R M6788 G := by
  exact symmetry u v required M6788 M783 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-1,1,1,0],[-1,0,0,1,-3,3,2,0],[-1,1,0,0,-4,4,3,0],[-1,0,1,0,-2,2,1,0],[0,0,0,0,-5,4,4,0],[0,0,0,0,-5,4,4,1],[0,0,0,0,-5,5,4,0],[0,0,0,0,-1,0,1,0]] (by rfl) n783
def M6842 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,10,-6)]
theorem n6842 : R M6842 G := by
  apply branch u v required M6842 false P20
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,2,0],[0,0,1,0,0,0,0,0],[1,-1,1,1,0,0,1,0],[1,-1,1,0,1,0,1,0],[1,-1,1,0,0,1,1,0],[2,-2,2,0,0,0,3,0],[3,-3,3,0,0,0,3,1],[1,-1,1,0,0,0,1,0]] (target:=M5227) (by rfl) n5227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M6857 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n6857 : R M6857 G := by
  exact symmetry u v required M6857 M1052 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-3,0,2,0],[-1,1,0,0,-4,0,3,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-5,1,3,0],[0,0,0,0,-5,0,4,0]] (by rfl) n1052
def M6872 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-14)]
theorem n6872 : R M6872 G := by
  apply branch u v required M6872 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,-1],[-1,0,1,0,-1,1,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,0,-1,1,1,-1],[-2,0,0,0,-2,2,0,-1],[-1,0,0,0,-1,1,0,-1]] (target:=M5424) (by rfl) n5424
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0,-1] (by decide +kernel) (by rfl)
def M6900 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,8,0,0),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,10,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6900 : R M6900 G := by
  apply branch u v required M6900 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,1,0,0,1,0,-1],[1,-1,1,0,0,0,1,-1],[1,-1,1,0,0,0,0,0],[1,-1,1,0,0,0,0,-1]] (target:=M6899) (by rfl) n6899
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M6902 : List V := [(1,0,0,0,0,6,0,2),(0,1,0,0,0,2,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,8,0,2),(0,0,0,0,0,0,2,-2)]
theorem n6902 : R M6902 G := by
  apply branch u v required M6902 false P62
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,3,0,0,3,0,-3],[1,-1,2,0,0,1,0,-1],[1,-1,1,1,0,1,0,-1],[2,-2,2,0,1,2,0,-2],[1,-1,1,0,0,2,0,-1],[3,-3,3,0,0,3,1,-3],[4,-4,4,0,0,4,1,-3],[4,-4,4,0,0,4,1,-4]] (target:=M6901) (by rfl) n6901
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M6918 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,2,0,0,2),(0,0,0,0,4,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4)]
theorem n6918 : R M6918 G := by
  apply branch u v required M6918 false P65
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,-1,1,0],[0,0,1,0,0,0,0,0],[-2,0,0,-1,0,-1,2,0],[-1,0,0,-1,1,-1,1,0],[-1,0,0,-1,0,0,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-2,0,0,-2,0,-1,2,0]] (target:=M6917) (by rfl) n6917
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6920 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,10)]
theorem n6920 : R M6920 G := by
  apply branch u v required M6920 false P65
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1,0],[0,0,1,0,0,0,0,0],[-1,0,-1,1,0,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,1,0,0,0,0,0],[1,0,1,0,0,0,-1,1],[-1,0,-1,0,0,0,1,0]] (target:=M6919) (by rfl) n6919
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,0] (by decide +kernel) (by rfl)
def M6928 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6928 : R M6928 G := by
  apply branch u v required M6928 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,1,0],[1,0,-1,0,1,0,0,1],[1,0,-1,0,1,0,0,0]] (target:=M6901) (by rfl) n6901
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M6941 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,8,-2)]
theorem n6941 : R M6941 G := by
  apply branch u v required M6941 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0,0,-1],[-1,0,2,0,-1,0,0,-1],[-1,0,1,1,-1,0,0,-1],[-3,0,3,0,-2,0,0,-1],[-2,0,2,0,-2,1,0,-1],[-1,0,1,0,-1,0,1,-1],[-1,0,1,0,-1,0,0,0],[-4,0,4,0,-4,0,0,-1]] (target:=M6261) (by rfl) n6261
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M6953 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,8,0,0,-6),(0,0,0,1,6,0,0,-4),(0,0,0,0,10,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6953 : R M6953 G := by
  apply branch u v required M6953 false P65
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-1,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,2,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,-1,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,-1,1,0,0,0],[3,0,0,-2,3,0,0,0],[2,0,0,-2,3,0,0,0],[3,0,0,-3,3,1,0,0],[1,0,0,-1,1,0,1,0],[1,0,0,-1,1,0,0,1],[1,0,0,-1,1,0,0,0]] (target:=M6952) (by rfl) n6952
def M7001 : List V := [(1,0,0,0,0,0,10,-16),(0,1,0,0,0,0,12,-20),(0,0,1,0,0,0,2,-4),(0,0,0,1,0,0,6,-10),(0,0,0,0,2,0,4,-8),(0,0,0,0,0,2,6,-12),(0,0,0,0,0,0,14,-24)]
theorem n7001 : R M7001 G := by
  apply branch u v required M7001 false P64
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,0,-4,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-1,-2,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,-2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,2,0,-1],[1,-1,1,0,1,1,0,-1],[6,-6,0,1,6,6,0,-1],[4,-4,0,0,5,4,0,-1],[5,-5,0,0,5,6,0,-1],[4,-4,0,0,4,4,1,-1],[8,-8,0,0,8,8,0,-1],[7,-7,0,0,7,7,0,-1]] (target:=M5489) (by rfl) n5489
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-3,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,-4,0,3] (by decide +kernel) (by rfl)
def M7011 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-6)]
theorem n7011 : R M7011 G := by
  apply branch u v required M7011 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[0,0,1,0,0,0,0,0],[-2,2,0,-1,0,0,2,-1],[-1,1,0,-1,1,0,1,-1],[-1,1,0,-1,0,1,1,-1],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1,0],[-2,2,0,-2,0,0,2,-1]] (target:=M5026) (by rfl) n5026
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1,0,-1] (by decide +kernel) (by rfl)
def M7020 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,-8)]
theorem n7020 : R M7020 G := by
  apply branch u v required M7020 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,1,-1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,-2,2,0],[0,0,1,0,0,0,0,0],[2,0,0,-1,2,-2,2,0],[3,0,0,-3,4,-3,3,0],[2,0,0,-2,2,-1,2,0],[0,0,0,0,0,0,1,0],[4,0,0,-4,4,-4,4,1],[1,0,0,-1,1,-1,1,0]] (target:=M5289) (by rfl) n5289
def M7028 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,-2)]
theorem n7028 : R M7028 G := by
  apply branch u v required M7028 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,1,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1,0],[-1,1,0,-1,0,0,1,-1]] (target:=M5227) (by rfl) n5227
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M7124 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n7124 : R M7124 G := by
  apply branch u v required M7124 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7110) (by rfl) n7110
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,0,0],[-1,1,0,-1,-1,1],[0,0,0,0,0,1]] (target:=M7119) (by rfl) n7119
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7121) (by rfl) n7121
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M7153 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-6)]
theorem n7153 : R M7153 G := by
  apply branch u v required M7153 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,0,0],[1,-1,1,0,0,0,-1,1],[1,-1,1,0,0,0,-1,0]] (target:=M7151) (by rfl) n7151
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M7157 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,2)]
theorem n7157 : R M7157 G := by
  apply branch u v required M7157 false P50
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,-1,0,-1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,0,0,0],[-1,1,0,-1,0,-1,1,0],[0,0,0,0,0,0,0,1],[-1,1,0,-1,0,-1,0,0]] (target:=M7156) (by rfl) n7156
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M7171 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,2)]
theorem n7171 : R M7171 G := by
  apply branch u v required M7171 false P31
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,-1,1,0],[0,0,0,1,0,0,0,0],[1,1,0,0,1,-1,1,0],[1,1,0,0,0,0,1,0],[1,1,0,0,0,-1,2,0],[0,0,0,0,0,0,0,1],[1,1,0,0,0,-1,1,0]] (target:=M7156) (by rfl) n7156
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2] (by decide +kernel) (by rfl)
def M7181 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-12),(0,0,0,0,0,0,2,-8)]
theorem n7181 : R M7181 G := by
  apply branch u v required M7181 false P21
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,1,0,-1],[-2,2,0,-2,0,0,1,-2],[-1,1,0,-1,0,0,0,0],[-1,1,0,-1,0,0,0,-1]] (target:=M7156) (by rfl) n7156
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,2,0,-2] (by decide +kernel) (by rfl)
def M7216 : List V := [(1,0,0,0,0,2,2,-4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-6)]
theorem n7216 : R M7216 G := by
  apply branch u v required M7216 false P19
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,2,-1,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,3,0,0,3,-2,2],[1,-1,2,0,0,1,-1,1],[0,0,0,1,0,0,0,0],[2,-2,2,0,1,2,-1,1],[1,-1,1,0,0,2,-1,1],[3,-3,3,0,0,3,-1,2],[2,-2,2,0,0,2,-1,2],[4,-4,4,0,0,4,-2,3]] (target:=M7214) (by rfl) n7214
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
def M7226 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-10)]
theorem n7226 : R M7226 G := by
  apply branch u v required M7226 false P33
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,-1,0,0,1,1,-1,0],[0,0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0,0],[-1,-1,0,0,0,1,-1,1],[-1,-1,0,0,0,1,-1,0]] (target:=M7224) (by rfl) n7224
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M7279 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-12),(0,0,0,0,0,0,2,-8)]
theorem n7279 : R M7279 G := by
  apply branch u v required M7279 false P19
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,1,0,-1],[-2,2,0,-2,0,0,1,-2],[-1,1,0,-1,0,0,0,0],[-1,1,0,-1,0,0,0,-1]] (target:=M7277) (by rfl) n7277
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,3,-3] (by decide +kernel) (by rfl)
def M7298 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,2)]
theorem n7298 : R M7298 G := by
  apply branch u v required M7298 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,1,0,0,0,0,1],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,1,-1],[0,0,0,0,0,0,0,1],[-1,0,1,0,-1,0,0,1]] (target:=M7297) (by rfl) n7297
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
def M7310 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n7310 : R M7310 G := by
  apply branch u v required M7310 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,36] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,1,-1],[1,0,1,1,0,-1,0,1,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,0,1,0,-1,1,1,-1],[1,0,0,1,0,-1,0,2,-1],[-1,0,0,-1,0,1,0,-1,1]] (target:=M7309) (by rfl) n7309
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,-1],[1,-1,2,0,0,0,1,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,-1,1,0,0,0,2,0,-1],[1,-1,1,0,0,0,1,1,-1],[-1,1,-1,0,0,0,-1,0,1]] (target:=M7309) (by rfl) n7309
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,27,0,0,0,27,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,2,-1] (by decide +kernel) (by rfl)
def M7329 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n7329 : R M7329 G := by
  exact symmetry u v required M7329 M1945 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,1,0,0,-3,0,0,2],[-1,0,0,1,-4,0,0,3],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,0,1,3],[0,0,0,0,-5,1,0,3],[0,0,0,0,-5,0,0,4]] (by rfl) n1945
def M7347 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,-8),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,4,-10)]
theorem n7347 : R M7347 G := by
  apply branch u v required M7347 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,1,-1,1,1,-1,-1],[-1,0,1,-1,0,2,-1,-1],[-2,0,2,-2,0,2,-1,-1],[-1,0,1,-1,0,1,-1,0],[-2,0,2,-2,0,2,-2,-1]] (target:=M7309) (by rfl) n7309
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M7355 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-12),(0,0,0,0,0,0,2,-8)]
theorem n7355 : R M7355 G := by
  apply branch u v required M7355 false P38
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,1,1,0,-1,0],[1,0,-1,1,0,1,-1,0],[2,0,-2,2,0,0,-1,0],[1,0,-1,1,0,0,-1,1],[1,0,-1,1,0,0,-1,0]] (target:=M7277) (by rfl) n7277
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M7366 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n7366 : R M7366 G := by
  exact symmetry u v required M7366 M1945 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-2,2,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,0,1,-3,3,0,-1],[-1,1,0,0,-4,4,0,-1],[0,0,0,0,-4,3,0,0],[0,0,0,0,-4,3,1,0],[0,0,0,0,-5,4,0,0],[0,0,0,0,-5,5,0,-1]] (by rfl) n1945
def M7375 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-6),(0,0,0,0,2,2,0,-8),(0,0,0,0,0,4,0,-10),(0,0,0,0,0,0,2,-4)]
theorem n7375 : R M7375 G := by
  apply branch u v required M7375 false P45
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1,0],[-1,1,0,0,0,0,-1,0],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,-1,0],[-1,1,-1,0,0,1,-1,0],[-1,1,-1,0,0,0,0,0],[-2,2,-2,0,0,0,-1,1],[-2,2,-2,0,0,0,-1,0]] (target:=M7374) (by rfl) n7374
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-1,-3] (by decide +kernel) (by rfl)
def M7386 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n7386 : R M7386 G := by
  exact symmetry u v required M7386 M1569 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n1569
def M7395 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,4,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-6),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,6,0,-8),(0,0,0,0,0,0,2,-4)]
theorem n7395 : R M7395 G := by
  apply branch u v required M7395 false P24
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0,0],[-2,2,1,0,-2,0,0,0],[0,0,0,1,0,0,0,0],[-2,2,0,0,-1,0,0,0],[-2,2,0,0,-2,1,0,0],[-2,2,0,0,-2,0,1,0],[-3,3,0,0,-3,0,1,1],[-3,3,0,0,-3,0,1,0]] (target:=M7394) (by rfl) n7394
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,1] (by decide +kernel) (by rfl)
def M7413 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-10)]
theorem n7413 : R M7413 G := by
  apply branch u v required M7413 false P31
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[-1,-1,1,0,0,1,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0,0],[-1,-1,0,0,0,1,-1,1],[-1,-1,0,0,0,1,-1,0]] (target:=M7309) (by rfl) n7309
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M7422 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n7422 : R M7422 G := by
  apply branch u v required M7422 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,-9,0,0,9,-9,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,0,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-9,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,1,1,0,-1,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M7421) (by rfl) n7421
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,-4,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2,0] (by decide +kernel) (by rfl)
def M7466 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n7466 : R M7466 G := by
  apply branch u v required M7466 false P40
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,-1,0],[0,0,0,0,1,0,0,0],[-1,0,1,0,-1,1,-1,0],[-1,0,1,0,-1,0,0,0],[-1,0,1,0,-1,0,-1,1],[-1,0,1,0,-1,0,-1,0]] (target:=M7465) (by rfl) n7465
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M7491 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n7491 : R M7491 G := by
  apply branch u v required M7491 false P27
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0],[-1,0,1,-1,0,1,0,0],[-1,0,0,0,0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,1,0],[-1,0,0,-1,0,1,0,1],[-1,0,0,-1,0,1,0,0]] (target:=M7490) (by rfl) n7490
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M7510 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,4,0,-10),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,0,-10),(0,0,0,0,0,6,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n7510 : R M7510 G := by
  apply branch u v required M7510 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[-2,-2,1,0,0,2,-2,0],[-3,-3,0,1,0,3,-2,0],[0,0,0,0,1,0,0,0],[-2,-2,0,0,0,3,-2,0],[-2,-2,0,0,0,2,-1,0],[-3,-3,0,0,0,3,-2,1],[-3,-3,0,0,0,3,-2,0]] (target:=M7465) (by rfl) n7465
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M7521 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,12,-2),(0,0,1,0,0,0,16,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,12,-2),(0,0,0,0,0,2,8,-2),(0,0,0,0,0,0,18,-2)]
theorem n7521 : R M7521 G := by
  apply branch u v required M7521 false P70
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-4,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,3,0,0,0,-2],[6,-6,1,6,0,0,0,-4],[2,-2,0,3,0,0,0,-2],[7,-7,0,7,1,0,0,-4],[6,-6,0,6,0,1,0,-4],[1,-1,0,1,0,0,1,-1],[2,-2,0,2,0,0,0,-1],[9,-9,0,9,0,0,0,-5]] (target:=M7297) (by rfl) n7297
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,-3,0,0] (by decide +kernel) (by rfl)
def M7528 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-2)]
theorem n7528 : R M7528 G := by
  apply branch u v required M7528 false P54
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,-1,-1],[1,1,0,1,0,1,-1,-1],[0,0,0,0,1,0,0,0],[1,1,0,0,0,2,-1,-1],[1,1,0,0,0,1,0,-1],[1,1,0,0,0,1,-1,0],[1,1,0,0,0,1,-1,-1]] (target:=M7527) (by rfl) n7527
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-4,0,0,0,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,0,1] (by decide +kernel) (by rfl)
def M7536 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,-2),(0,0,1,0,0,0,12,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,8,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,14,-2)]
theorem n7536 : R M7536 G := by
  apply branch u v required M7536 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,-3,0,3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-5,1,0,5,-5,0,0,-4],[-2,0,1,2,-2,0,0,-2],[-3,0,0,4,-3,0,0,-3],[-4,0,0,4,-3,0,0,-3],[-2,0,0,2,-2,1,0,-2],[-1,0,0,1,-1,0,1,-1],[-3,0,0,3,-3,0,0,-2],[-7,0,0,7,-7,0,0,-5]] (target:=M7535) (by rfl) n7535
def M7550 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,6,4),(0,0,1,0,0,0,8,6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,4),(0,0,0,0,0,2,2,4),(0,0,0,0,0,0,10,6)]
theorem n7550 : R M7550 G := by
  apply branch u v required M7550 false P73
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,0,-1],[2,0,1,2,0,0,0,-2],[3,0,0,4,0,0,0,-3],[0,0,0,0,1,0,0,0],[2,0,0,2,0,1,0,-2],[2,0,0,2,0,0,1,-2],[3,0,0,3,0,0,0,-2],[-1,0,0,-1,0,0,0,1]] (target:=M7547) (by rfl) n7547
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1,0],[-2,2,1,0,-2,0,-2,0],[-3,3,0,1,-3,0,-3,0],[0,0,0,0,1,0,0,0],[-2,2,0,0,-2,1,-2,0],[-2,2,0,0,-2,0,-1,0],[-3,3,0,0,-3,0,-3,1],[1,-1,0,0,1,0,1,0]] (target:=M7547) (by rfl) n7547
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,0,-1,-1] (by decide +kernel) (by rfl)
def M7587 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,-2)]
theorem n7587 : R M7587 G := by
  apply branch u v required M7587 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1,-1],[-1,1,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,1,0],[-1,1,-1,0,0,0,1,-1]] (target:=M7586) (by rfl) n7586
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M7612 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-8),(0,0,0,0,0,0,2,-4)]
theorem n7612 : R M7612 G := by
  apply branch u v required M7612 false P29
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,0,0,0,0,-1],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,1,0,-1],[-1,0,1,-1,0,0,1,-1],[-1,0,1,-1,0,0,0,0],[-1,0,1,-1,0,0,0,-1]] (target:=M6487) (by rfl) n6487
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
def M7630 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n7630 : R M7630 G := by
  apply branch u v required M7630 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,-1,1,0,0,1,0],[1,1,0,1,0,-1,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M7624) (by rfl) n7624
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-1,1],[2,0,2,0,0,-1,0]] (target:=M7627) (by rfl) n7627
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,-1],[0,0,1,0,0,0,0],[-1,1,0,1,-1,-1,-1],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,-1],[-2,2,0,0,-2,-1,-1],[-2,2,0,0,-2,-1,-2]] (target:=M7627) (by rfl) n7627
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,0,1],[-1,0,1,1,-1,0,-1],[0,0,0,0,1,0,0],[-1,0,1,0,-1,1,-1],[-1,0,1,0,-1,0,0],[-1,0,1,0,-1,0,-1]] (target:=M7629) (by rfl) n7629
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,-1] (by decide +kernel) (by rfl)
def M7646 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n7646 : R M7646 G := by
  apply branch u v required M7646 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,1,0]] (target:=M7645) (by rfl) n7645
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,1]] (target:=M7629) (by rfl) n7629
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,-1,1] (by decide +kernel) (by rfl)
def M7659 : List V := [(1,0,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n7659 : R M7659 G := by
  exact symmetry u v required M7659 M762 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,-2,0,2,0],[-1,0,1,-1,0,1,0],[-1,1,0,-3,0,2,0],[0,0,0,-3,0,2,0],[0,0,0,-3,0,2,1],[0,0,0,-3,1,2,0],[0,0,0,-4,0,3,0]] (by rfl) n762
def M7666 : List V := [(1,0,0,0,0,0,-4,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7666 : R M7666 G := by
  exact symmetry u v required M7666 M769 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-1,1,0],[-1,0,0,1,-1,0,0],[-1,1,0,0,-2,2,0],[-1,0,1,0,-1,2,0],[0,0,0,0,-1,2,0],[0,0,0,0,-1,2,1],[0,0,0,0,-1,3,0]] (by rfl) n769
#print axioms n6766
end Sun34.PaperC.Five
