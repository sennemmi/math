import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M9860 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,-4,0,6),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4)]
theorem n9860 : R M9860 G := by
  apply branch u v required M9860 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-2,0,1,0,-2,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[1,0,0,0,1,1],[-1,0,0,0,-1,0]] (target:=M9850) (by rfl) n9850
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1],[1,0,0,1,0,1],[1,0,-1,2,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M9851) (by rfl) n9851
  · exact castRows u v required _ [[1,1,-1,0,1,0],[2,0,-1,0,2,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[1,0,-1,0,1,0]] (target:=M9859) (by rfl) n9859
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
def M9884 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,4,-2,-2)]
theorem n9884 : R M9884 G := by
  apply branch u v required M9884 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0],[1,-1,1,1,0,-1],[0,0,0,1,0,0],[1,-1,0,1,1,-1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M9874) (by rfl) n9874
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[-1,0,2,0,-1,-1],[0,0,0,1,0,0],[-1,0,1,0,0,-1],[1,0,-1,0,1,1],[0,0,0,0,0,1]] (target:=M9883) (by rfl) n9883
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M9887 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n9887 : R M9887 G := by
  exact symmetry u v required M9887 M2430 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n2430
def M9889 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n9889 : R M9889 G := by
  exact symmetry u v required M9889 M7313 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-1,0],[0,0,1,0,0,-3,1],[0,0,0,1,0,1,-1],[0,1,0,0,0,-2,1],[0,0,0,0,1,-4,2],[0,0,0,0,0,-3,2],[0,0,0,0,0,-5,3]] (by rfl) n7313
def M9923 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-4,4,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-4,6,0),(0,0,0,0,2,2,-4,0)]
theorem n9923 : R M9923 G := by
  apply branch u v required M9923 false P87
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M9909) (by rfl) n9909
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0],[-2,2,1,0,-2,0],[-1,1,0,1,-1,0],[-3,3,0,0,-2,0],[2,-2,0,0,2,1],[1,-1,0,0,1,0]] (target:=M9915) (by rfl) n9915
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1],[-2,0,3,0,-2,2],[-1,0,1,1,-1,1],[-2,0,2,0,-1,2],[1,0,-1,0,1,0],[-1,0,1,0,-1,1]] (target:=M9922) (by rfl) n9922
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M9929 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9929 : R M9929 G := by
  exact symmetry u v required M9929 M5360 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,1],[0,0,0,0,1,0]] (by rfl) n5360
def M9981 : List V := [(1,0,0,0,0,-4,0,6),(0,1,0,0,0,-6,0,8),(0,0,1,0,0,-2,0,4),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9981 : R M9981 G := by
  apply branch u v required M9981 false P72
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-2,-2,1,0,0,2],[-1,-1,0,1,0,1],[1,1,0,0,1,-1],[-1,-1,0,0,0,1],[0,0,0,0,0,1]] (target:=M9959) (by rfl) n9959
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,3,0,0],[4,-4,1,4,0,0],[2,-2,0,3,0,0],[-3,3,0,-3,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M9970) (by rfl) n9970
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9978) (by rfl) n9978
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M10003 : List V := [(1,0,0,0,0,-4,0,8),(0,1,0,0,0,-6,0,10),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n10003 : R M10003 G := by
  apply branch u v required M10003 false P17
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[-1,0,-1,1,0,0,0],[-1,0,-1,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M9998) (by rfl) n9998
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[1,0,0,1,0,1,0],[-1,0,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M10001) (by rfl) n10001
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,-1,0] (by decide +kernel) (by rfl)
def M10039 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n10039 : R M10039 G := by
  apply branch u v required M10039 false P28
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M10023) (by rfl) n10023
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M10029) (by rfl) n10029
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1],[1,-1,1,1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,-1],[0,0,0,0,0,1]] (target:=M10037) (by rfl) n10037
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M10050 : List V := [(1,0,0,0,0,2,-4,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-4,0)]
theorem n10050 : R M10050 G := by
  apply branch u v required M10050 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[1,-1,1,0,1,0,0],[1,-1,0,1,1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,1],[1,-1,0,0,1,0,0]] (target:=M10049) (by rfl) n10049
  · exact castRows u v required _ [[1,1,-1,1,0,-1,0],[0,0,1,0,0,0,0],[1,0,-1,2,0,-1,0],[1,0,-1,1,1,-1,0],[1,0,-1,1,0,0,0],[-1,0,1,-1,0,1,0]] (target:=M9850) (by rfl) n9850
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,0,0] (by decide +kernel) (by rfl)
def M10054 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,-6,6),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,-4,0)]
theorem n10054 : R M10054 G := by
  apply branch u v required M10054 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,-1],[1,-1,1,0,1,0,-1],[1,-1,0,1,1,0,-1],[1,-1,0,0,2,0,-1],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[2,-2,0,0,2,0,-1]] (target:=M10053) (by rfl) n10053
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,-1,0],[1,0,-1,2,0,-1,0],[1,0,-1,1,1,-1,0],[0,0,0,0,0,1,0],[-1,0,1,-1,0,1,0]] (target:=M9850) (by rfl) n9850
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M10078 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n10078 : R M10078 G := by
  apply branch u v required M10078 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[3,0,1,0,3,-3,0,-2],[1,0,0,1,1,-1,0,-1],[4,0,0,0,5,-4,0,-3],[5,0,0,0,5,-4,0,-3],[3,0,0,0,3,-3,1,-2],[2,0,0,0,2,-2,0,-1],[5,0,0,0,5,-5,0,-3]] (target:=M10076) (by rfl) n10076
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M10084 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-4,4),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,-4,2)]
theorem n10084 : R M10084 G := by
  exact symmetry u v required M10084 M6658 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,1,0,0,0,-2],[0,0,1,0,0,-2],[0,0,0,0,1,2],[0,0,0,0,0,1]] (by rfl) n6658
def M10093 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-4,4),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-4,2)]
theorem n10093 : R M10093 G := by
  apply branch u v required M10093 false P9
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[-2,0,-2,1,0,1,0],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,0],[-2,0,-2,0,0,1,1],[-2,0,-2,0,0,1,0]] (target:=M10091) (by rfl) n10091
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,0,4,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,-4,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,-2,0] (by decide +kernel) (by rfl)
def M10112 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,2,-6)]
theorem n10112 : R M10112 G := by
  apply branch u v required M10112 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,3,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,-1,0],[1,0,-1,1,1,-1,0],[1,0,-1,0,2,-1,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,-1,1],[2,0,-2,0,2,-2,1]] (target:=M10111) (by rfl) n10111
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M10119 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-4,6),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-2,0)]
theorem n10119 : R M10119 G := by
  apply branch u v required M10119 false P42
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,1,0],[-1,0,-1,1,0,1,0],[-1,0,-1,0,1,1,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,1,1],[-1,0,-1,0,0,1,0]] (target:=M10115) (by rfl) n10115
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,3] (by decide +kernel) (by rfl)
def M10136 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n10136 : R M10136 G := by
  exact symmetry u v required M10136 M5106 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,4,-3],[0,0,1,0,0,0,0],[0,1,0,0,0,1,-1],[0,0,0,1,0,2,-2],[0,0,0,0,1,1,-1],[0,0,0,0,0,2,-1],[0,0,0,0,0,5,-3]] (by rfl) n5106
def M10184 : List V := [(1,0,0,0,0,6,2,-4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,2,-2),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,8,2,-6)]
theorem n10184 : R M10184 G := by
  apply branch u v required M10184 false P49
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,-2],[0,0,1,0,0,0,0],[1,1,0,1,0,0,-1],[1,1,0,0,1,0,-1],[1,1,0,0,0,1,-1],[3,3,0,0,0,0,-2],[1,1,0,0,0,0,-1]] (target:=M10175) (by rfl) n10175
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,0],[-3,0,-2,0,0,-3,2],[-2,0,-2,1,0,-2,1],[1,0,1,0,1,1,-1],[-3,0,-3,0,0,-2,2],[-1,0,-1,0,0,-1,1],[-4,0,-4,0,0,-4,3]] (target:=M10178) (by rfl) n10178
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0] (by decide +kernel) (by rfl)
def M10221 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,-2,2,0,2),(0,0,0,1,4,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n10221 : R M10221 G := by
  apply branch u v required M10221 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,1,0,1,0,0],[-1,-1,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M10199) (by rfl) n10199
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10216) (by rfl) n10216
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M10233 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-4,2),(0,0,0,1,4,0,-2,0),(0,0,0,0,6,0,-8,2),(0,0,0,0,0,2,-2,0)]
theorem n10233 : R M10233 G := by
  exact symmetry u v required M10233 M4707 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,-2],[0,1,0,0,0,1],[0,0,0,1,0,-1],[0,0,0,0,1,-4],[0,0,0,0,0,-1]] (by rfl) n4707
def M10249 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,6,0,0),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,8,0,-2)]
theorem n10249 : R M10249 G := by
  apply branch u v required M10249 false P99
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,-1],[1,1,1,0,0,0,-1],[2,2,0,1,0,0,-1],[1,1,0,0,1,0,-1],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M10239) (by rfl) n10239
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,0,2,2,-3],[1,0,1,0,1,1,-2],[3,0,0,1,3,3,-4],[1,0,0,0,2,1,-2],[2,0,0,0,2,3,-3],[1,0,0,0,1,1,-1],[4,0,0,0,4,4,-5]] (target:=M10246) (by rfl) n10246
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,-1],[-1,1,1,-1,0,0,-1],[-3,3,0,-2,0,0,-1],[-1,1,0,-1,1,0,-1],[-2,2,0,-2,0,1,-1],[-1,1,0,-1,0,0,0],[-4,4,0,-4,0,0,-1]] (target:=M10246) (by rfl) n10246
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M10268 : List V := [(1,0,0,0,0,10,0,-4),(0,1,0,0,0,12,0,-6),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,14,0,-6)]
theorem n10268 : R M10268 G := by
  apply branch u v required M10268 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,1,-4,0,0,4,1],[-2,0,-1,0,0,2,0],[-5,0,-5,1,0,5,2],[-3,0,-3,0,1,3,1],[-3,0,-3,0,0,4,1],[-2,0,-2,0,0,2,1],[-7,0,-7,0,0,7,3]] (target:=M10246) (by rfl) n10246
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,2,0],[-3,0,1,0,-3,3,0],[-1,0,0,1,-1,1,0],[-1,0,0,0,0,1,0],[-1,0,0,0,-1,2,0],[-3,0,0,0,-3,3,1],[-1,0,0,0,-1,1,0]] (target:=M10265) (by rfl) n10265
  · exact castRows u v required _ [[-2,3,-2,0,0,0,0],[-3,3,-2,0,0,0,0],[-1,1,-1,1,0,0,0],[-1,1,-1,0,1,0,0],[-1,1,-1,0,0,1,0],[-3,3,-3,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M10265) (by rfl) n10265
  · exact castRows u v required _ [[-4,5,0,-4,0,0,-3],[-2,2,1,-2,0,0,-2],[-5,5,0,-4,0,0,-3],[-3,3,0,-3,1,0,-2],[-3,3,0,-3,0,1,-2],[-2,2,0,-2,0,0,-1],[-7,7,0,-7,0,0,-4]] (target:=M10246) (by rfl) n10246
  · exact castRows u v required _ [[-3,4,0,0,-3,0,-2],[-5,5,1,0,-5,0,-3],[-2,2,0,1,-2,0,-1],[-4,4,0,0,-3,0,-2],[-4,4,0,0,-4,1,-2],[-5,5,0,0,-5,0,-2],[-7,7,0,0,-7,0,-3]] (target:=M10266) (by rfl) n10266
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M10293 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,4,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n10293 : R M10293 G := by
  apply branch u v required M10293 false P43
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,-1,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M10280) (by rfl) n10280
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10291) (by rfl) n10291
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M10296 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,0)]
theorem n10296 : R M10296 G := by
  exact symmetry u v required M10296 M3849 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3849
def M10323 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,-2,-2,0)]
theorem n10323 : R M10323 G := by
  apply branch u v required M10323 false P44
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M10320) (by rfl) n10320
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M10341 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,8,-10)]
theorem n10341 : R M10341 G := by
  apply branch u v required M10341 false P8
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1],[-1,1,0,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,1]] (target:=M10333) (by rfl) n10333
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0],[1,0,0,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,0,1,0,0]] (target:=M10340) (by rfl) n10340
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M10343 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,2,-4)]
theorem n10343 : R M10343 G := by
  exact symmetry u v required M10343 M7525 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,-1],[0,1,0,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n7525
def M10370 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,2,-2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,0,0,-2)]
theorem n10370 : R M10370 G := by
  apply branch u v required M10370 false P95
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[1,0,0,1,0,0]] (target:=M10364) (by rfl) n10364
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M10400 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,8,2,-2),(0,0,0,1,0,6,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,10,0,-2)]
theorem n10400 : R M10400 G := by
  apply branch u v required M10400 false P29
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,-1],[-4,4,-3,0,0,0,-1],[-1,1,-1,1,0,0,-1],[-2,2,-2,0,1,0,-1],[-2,2,-2,0,0,1,-1],[-1,1,-1,0,0,0,0],[-5,5,-5,0,0,0,-1]] (target:=M10392) (by rfl) n10392
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-1,1,0,0,-1,0,0]] (target:=M10399) (by rfl) n10399
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M10425 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,12,-10),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-8,6)]
theorem n10425 : R M10425 G := by
  apply branch u v required M10425 false P23
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,-1,1],[1,0,0,-1,1,2,-1],[1,0,0,-1,1,1,0],[1,0,0,-1,1,1,-1]] (target:=M10424) (by rfl) n10424
def M10453 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,-2,0),(0,0,0,0,0,2,2,-4)]
theorem n10453 : R M10453 G := by
  apply branch u v required M10453 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,-1],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M10442) (by rfl) n10442
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M10452) (by rfl) n10452
def M10459 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n10459 : R M10459 G := by
  exact symmetry u v required M10459 M7532 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,1,0,0,0,-1],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n7532
def M10467 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,4,2,0,-4),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n10467 : R M10467 G := by
  apply branch u v required M10467 false P37
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,1],[-2,-2,1,0,0,1,-2],[0,0,0,1,0,0,0],[-1,-1,0,0,1,0,-1],[2,2,0,0,0,-1,2],[3,3,0,0,0,-2,3],[0,0,0,0,0,0,1]] (target:=M10460) (by rfl) n10460
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[1,0,2,0,0,-1,0],[0,0,0,1,0,0,0],[-1,0,-1,0,1,0,0],[2,0,2,0,0,-1,0],[3,0,3,0,0,-2,0],[0,0,0,0,0,0,1]] (target:=M10463) (by rfl) n10463
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,-1,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0],[2,0,-1,0,2,-1,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,-1,0],[-2,0,2,0,-2,1,0],[-3,0,3,0,-3,1,0],[0,0,0,0,0,0,1]] (target:=M10460) (by rfl) n10460
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,2,0] (by decide +kernel) (by rfl)
def M10470 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n10470 : R M10470 G := by
  exact symmetry u v required M10470 M7426 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,3,-3],[0,0,0,1,0,4,-3],[0,1,0,0,0,0,0],[0,0,1,0,0,2,-2],[0,0,0,0,1,2,-2],[0,0,0,0,0,1,-1],[0,0,0,0,0,5,-4]] (by rfl) n7426
def M10498 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,4,-6,2),(0,0,0,0,0,6,-8,4)]
theorem n10498 : R M10498 G := by
  apply branch u v required M10498 false P16
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,-1],[1,-1,2,0,0,0,-1],[-1,1,-1,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,-1],[1,-1,1,0,0,0,0],[3,-3,3,0,0,0,-1]] (target:=M7367) (by rfl) n7367
  · exact castRows u v required _ [[1,0,0,1,0,1,-1],[2,-2,1,2,0,2,-2],[1,-1,0,2,0,1,-1],[0,0,0,0,1,0,0],[2,-2,0,2,0,3,-2],[2,-2,0,2,0,2,-1],[3,-3,0,3,0,3,-2]] (target:=M10496) (by rfl) n10496
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,-1] (by decide +kernel) (by rfl)
def M10524 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,6,0,-2,-4),(0,0,0,0,0,2,-2,0)]
theorem n10524 : R M10524 G := by
  apply branch u v required M10524 false P59
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,-1],[2,0,3,0,0,-2,-2],[1,0,1,1,0,-1,-1],[0,0,0,0,1,0,0],[2,0,2,0,0,-1,-2],[3,0,3,0,0,-2,-2],[3,0,3,0,0,-2,-3]] (target:=M10518) (by rfl) n10518
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,-1],[1,0,0,0,1,0,0],[1,0,0,0,1,0,-1]] (target:=M10521) (by rfl) n10521
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M10532 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,-2,0)]
theorem n10532 : R M10532 G := by
  apply branch u v required M10532 false P7
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,-1,0],[1,0,1,1,0,-1,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[3,0,0,3,0,-1,1],[3,0,0,3,0,-1,0]] (target:=M10340) (by rfl) n10340
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,0,1],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[1,-1,0,1,0,0,-1]] (target:=M10531) (by rfl) n10531
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M10574 : List V := [(1,0,0,0,0,-2,2,2),(0,1,0,0,0,-4,4,2),(0,0,1,0,0,-2,4,0),(0,0,0,1,0,-6,6,2),(0,0,0,0,2,2,-2,-2)]
theorem n10574 : R M10574 G := by
  apply branch u v required M10574 false P35
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-1,-1,1,0,0,1],[-1,-1,0,1,0,1],[-1,-1,0,0,1,1],[0,0,0,0,0,1],[-1,-1,0,0,0,1]] (target:=M10560) (by rfl) n10560
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1],[-1,0,1,0,-1,1],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[0,0,0,0,0,1],[-1,0,0,0,-1,1]] (target:=M10570) (by rfl) n10570
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M10600 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-4,0,0),(0,0,1,0,0,-6,2,0),(0,0,0,1,0,-2,0,0),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,0,2)]
theorem n10600 : R M10600 G := by
  apply branch u v required M10600 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,-1,1,0,0],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M10597) (by rfl) n10597
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,-1] (by decide +kernel) (by rfl)
def M10611 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,0),(0,0,1,-1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n10611 : R M10611 G := by
  apply branch u v required M10611 false P83
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,-1],[-1,0,0,0,0,0],[-1,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10608) (by rfl) n10608
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,0,0] (by decide +kernel) (by rfl)
def M10625 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,2,0,0,0),(0,0,1,-1,0,0,2,0),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n10625 : R M10625 G := by
  apply branch u v required M10625 false P89
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,-1,0],[-1,0,0,0,0,0],[-1,0,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10620) (by rfl) n10620
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,0,0] (by decide +kernel) (by rfl)
def M10647 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,4,0,0,-4),(0,0,0,0,6,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n10647 : R M10647 G := by
  apply branch u v required M10647 false P61
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,1,0,0,0],[2,-2,0,2,1,0,0],[2,-2,0,2,0,1,0],[0,0,0,0,0,0,1],[3,-3,0,3,0,1,0]] (target:=M10642) (by rfl) n10642
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,0]] (target:=M10645) (by rfl) n10645
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M10674 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-4),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,-4,4)]
theorem n10674 : R M10674 G := by
  apply branch u v required M10674 false P20
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-2,0,1,0,-2,0,0],[-2,0,0,1,-2,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[2,0,0,0,2,0,1],[-1,0,0,0,-1,0,0]] (target:=M10670) (by rfl) n10670
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,-2,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[1,0,1,-1,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,0],[-2,0,0,2,-2,1,1],[-2,0,0,2,-2,1,0]] (target:=M10673) (by rfl) n10673
def M10701 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n10701 : R M10701 G := by
  apply branch u v required M10701 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-2,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,0,2,-2,1,0],[-2,0,0,2,-2,0,1],[-3,0,0,3,-3,0,1]] (target:=M958) (by rfl) n958
def M10720 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n10720 : R M10720 G := by
  apply branch u v required M10720 false P40
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M10717) (by rfl) n10717
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M10733 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,4,-4,0)]
theorem n10733 : R M10733 G := by
  apply branch u v required M10733 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0],[1,-1,1,1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M10729) (by rfl) n10729
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,1,0,1],[2,0,-2,2,0,1]] (target:=M3786) (by rfl) n3786
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,0,-1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M3786) (by rfl) n3786
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M10732) (by rfl) n10732
def M10784 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n10784 : R M10784 G := by
  apply branch u v required M10784 false P19
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10769) (by rfl) n10769
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M10782) (by rfl) n10782
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2484) (by rfl) n2484
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
def M10835 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-2,-2,0)]
theorem n10835 : R M10835 G := by
  apply branch u v required M10835 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-2,2,-2,1,0,-1],[-2,2,-2,0,1,-1],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M10819) (by rfl) n10819
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M10827) (by rfl) n10827
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,1,-1,0],[-1,0,1,0,0,0],[1,0,-1,0,1,1],[1,0,-1,0,1,0]] (target:=M10834) (by rfl) n10834
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
#print axioms n9860
end Sun34.PaperC.Five
