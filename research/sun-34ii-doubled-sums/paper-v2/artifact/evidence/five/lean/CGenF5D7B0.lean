import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M71 : List V := [(1,0,0,0,0,0,0,2),(0,1,-1,0,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n71 : R M71 G := by
  apply branch u v required M71 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M55) (by rfl) n55
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,0,-1],[1,0,-1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M69) (by rfl) n69
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
def M582 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n582 : R M582 G := by
  apply branch u v required M582 false P42
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,1,0,0],[1,0,1,-1,1],[1,0,1,-1,0]] (target:=M219) (by rfl) n219
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M403) (by rfl) n403
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M580) (by rfl) n580
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M794 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n794 : R M794 G := by
  exact symmetry u v required M794 M793 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1],[0,1,0,0,3],[0,0,1,0,2],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n793
def M912 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n912 : R M912 G := by
  apply branch u v required M912 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M895) (by rfl) n895
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M909) (by rfl) n909
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M910) (by rfl) n910
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M961 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n961 : R M961 G := by
  apply branch u v required M961 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M950) (by rfl) n950
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M827) (by rfl) n827
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,0],[1,0,-1,0,1,-1]] (target:=M827) (by rfl) n827
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M960) (by rfl) n960
def M1101 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1101 : R M1101 G := by
  apply branch u v required M1101 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[1,0,1,0,1],[1,0,1,0,0]] (target:=M1008) (by rfl) n1008
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-2,2,-1,0,0],[0,0,0,1,0],[1,-1,1,0,1],[1,-1,1,0,0]] (target:=M1036) (by rfl) n1036
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1068) (by rfl) n1068
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M1099) (by rfl) n1099
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M1131 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1131 : R M1131 G := by
  apply branch u v required M1131 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,0]] (target:=M1114) (by rfl) n1114
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M1121) (by rfl) n1121
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M1130) (by rfl) n1130
def M1297 : List V := [(1,0,0,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n1297 : R M1297 G := by
  apply branch u v required M1297 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M1246) (by rfl) n1246
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (target:=M1270) (by rfl) n1270
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1286) (by rfl) n1286
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1296) (by rfl) n1296
def M1325 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1325 : R M1325 G := by
  apply branch u v required M1325 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[2,0,-1,2,0,-2],[1,0,-1,2,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,-1]] (target:=M1320) (by rfl) n1320
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M1324) (by rfl) n1324
def M1341 : List V := [(1,0,0,0,0,2,0,0),(0,1,-1,0,0,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1341 : R M1341 G := by
  apply branch u v required M1341 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,1,0],[-1,0,-1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1335) (by rfl) n1335
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1436 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1436 : R M1436 G := by
  apply branch u v required M1436 false P105
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-2,0,-1,0,0,0],[1,0,1,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M1418) (by rfl) n1418
  · exact castRows u v required _ [[1,1,0,1,0,0],[2,0,1,2,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M1430) (by rfl) n1430
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,1,0]] (target:=M1432) (by rfl) n1432
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M1585 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1585 : R M1585 G := by
  apply branch u v required M1585 false P40
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1513) (by rfl) n1513
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1541) (by rfl) n1541
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1584) (by rfl) n1584
def M1614 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1614 : R M1614 G := by
  apply branch u v required M1614 false P82
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,1,-1],[1,1,0,1,1,-1],[1,1,0,0,2,-1],[1,1,0,0,1,0],[1,1,0,0,1,-1]] (target:=M1603) (by rfl) n1603
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1610) (by rfl) n1610
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M1657 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,8,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1657 : R M1657 G := by
  apply branch u v required M1657 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M1648) (by rfl) n1648
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M1654) (by rfl) n1654
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M1684 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1684 : R M1684 G := by
  apply branch u v required M1684 false P83
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,1,-1],[1,1,0,1,1,-1],[1,1,0,0,2,-1],[1,1,0,0,1,0],[1,1,0,0,1,-1]] (target:=M1672) (by rfl) n1672
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1679) (by rfl) n1679
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M1714 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,8,-2,-2),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,8,-4,-2),(0,0,0,0,0,10,-4,-2)]
theorem n1714 : R M1714 G := by
  apply branch u v required M1714 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,1],[-1,1,-1,0,1,-1,1],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M1712) (by rfl) n1712
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M1822 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1822 : R M1822 G := by
  apply branch u v required M1822 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1761) (by rfl) n1761
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1783) (by rfl) n1783
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1820) (by rfl) n1820
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
def M1846 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1846 : R M1846 G := by
  apply branch u v required M1846 false P79
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,1,-1],[1,1,0,1,1,-1],[1,1,0,0,2,-1],[1,1,0,0,1,0],[1,1,0,0,1,-1]] (target:=M1835) (by rfl) n1835
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1842) (by rfl) n1842
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M1881 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,8,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1881 : R M1881 G := by
  apply branch u v required M1881 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M1874) (by rfl) n1874
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M1879) (by rfl) n1879
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0] (by decide +kernel) (by rfl)
def M1908 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1908 : R M1908 G := by
  apply branch u v required M1908 false P81
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,1,-1],[1,1,0,1,1,-1],[1,1,0,0,2,-1],[1,1,0,0,1,0],[1,1,0,0,1,-1]] (target:=M1896) (by rfl) n1896
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1902) (by rfl) n1902
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M1951 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1951 : R M1951 G := by
  apply branch u v required M1951 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M1935) (by rfl) n1935
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,1],[1,-1,1,0,0,0]] (target:=M1948) (by rfl) n1948
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M1958 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n1958 : R M1958 G := by
  apply branch u v required M1958 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,-1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1036) (by rfl) n1036
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1132) (by rfl) n1132
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,-1,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M1270) (by rfl) n1270
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M2051 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2051 : R M2051 G := by
  apply branch u v required M2051 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M1992) (by rfl) n1992
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2019) (by rfl) n2019
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2050) (by rfl) n2050
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M2104 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2104 : R M2104 G := by
  apply branch u v required M2104 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-2,0,1,0,-2,0],[-3,0,0,1,-3,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M2091) (by rfl) n2091
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M2095) (by rfl) n2095
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[2,0,1,-2,2,0],[3,0,0,-2,3,0],[1,0,0,-1,2,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M2103) (by rfl) n2103
def M2128 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2128 : R M2128 G := by
  exact symmetry u v required M2128 M1177 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n1177
def M2192 : List V := [(1,0,0,0,0,0,-2,4),(0,1,-1,0,0,0,-2,2),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2192 : R M2192 G := by
  apply branch u v required M2192 false P16
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[-1,-1,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,-1,0,0,0,0]] (target:=M2175) (by rfl) n2175
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2183) (by rfl) n2183
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,0,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2190) (by rfl) n2190
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,0,1,0]] (target:=M2175) (by rfl) n2175
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M2277 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-6,8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6)]
theorem n2277 : R M2277 G := by
  apply branch u v required M2277 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,1,0],[1,-1,1,0,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,1,0]] (target:=M2270) (by rfl) n2270
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,1,0],[-1,0,1,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,0,-1,1,0]] (target:=M2276) (by rfl) n2276
  · exact castRows u v required _ [[-1,1,0,1,-1,0,1],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,1],[-1,0,0,1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,1]] (target:=M2270) (by rfl) n2270
def M2320 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2320 : R M2320 G := by
  apply branch u v required M2320 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,1,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2314) (by rfl) n2314
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M2372 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2372 : R M2372 G := by
  apply branch u v required M2372 false P42
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[1,0,1,0,-1,0]] (target:=M2365) (by rfl) n2365
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2369) (by rfl) n2369
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M2418 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,8,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2418 : R M2418 G := by
  apply branch u v required M2418 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,1],[1,0,0,1,0,-1,1],[0,0,0,0,0,0,1]] (target:=M2413) (by rfl) n2413
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,-1],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,1],[1,-1,0,1,0,0,1],[0,0,0,0,0,0,1]] (target:=M2415) (by rfl) n2415
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,1,-2,0,2] (by decide +kernel) (by rfl)
def M2431 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2431 : R M2431 G := by
  apply branch u v required M2431 false P13
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,1],[1,0,0,1,0,0]] (target:=M2430) (by rfl) n2430
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-3,3,-2,0,0,-3],[-3,3,-3,1,0,-3],[-2,2,-2,0,1,-2],[1,-1,1,0,0,2],[1,-1,1,0,0,1]] (target:=M2103) (by rfl) n2103
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M2449 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n2449 : R M2449 G := by
  apply branch u v required M2449 false P43
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,0,-1],[-1,1,0,1,0,-1],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2446) (by rfl) n2446
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M2472 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-4,0),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,4,-4,0),(0,0,0,0,0,6,-4,0)]
theorem n2472 : R M2472 G := by
  apply branch u v required M2472 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,1],[-1,1,0,0,0,0,0],[-2,2,-2,1,0,0,1],[-2,2,-2,0,1,0,1],[-1,1,-1,0,0,1,0],[-1,1,-1,0,0,0,1],[-3,3,-3,0,0,0,2]] (target:=M2470) (by rfl) n2470
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M2526 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-6,2,2),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0)]
theorem n2526 : R M2526 G := by
  apply branch u v required M2526 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M2507) (by rfl) n2507
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M2518) (by rfl) n2518
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,1,-1,0],[-1,0,1,0,0,0],[0,0,0,0,0,1],[1,0,-1,0,1,0]] (target:=M2525) (by rfl) n2525
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M2573 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2573 : R M2573 G := by
  apply branch u v required M2573 false P46
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,1,0],[-1,0,0,-1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2567) (by rfl) n2567
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M2588 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n2588 : R M2588 G := by
  apply branch u v required M2588 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,2,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,1,-1],[1,-1,0,1,0,2,-1],[1,-1,0,1,0,1,0],[3,-3,0,3,0,3,-1]] (target:=M2587) (by rfl) n2587
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,2,-1] (by decide +kernel) (by rfl)
def M2624 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,-2,4,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,-2,0,0)]
theorem n2624 : R M2624 G := by
  apply branch u v required M2624 false P18
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M2615) (by rfl) n2615
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[2,0,0,-1,2,0],[2,0,0,-2,3,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M2623) (by rfl) n2623
def M2664 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2664 : R M2664 G := by
  exact symmetry u v required M2664 M1992 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n1992
def M2666 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2666 : R M2666 G := by
  exact symmetry u v required M2666 M2396 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1],[0,1,0,0,3],[0,0,1,0,2],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2396
def M2677 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2677 : R M2677 G := by
  apply branch u v required M2677 false P16
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M2674) (by rfl) n2674
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[-3,3,1,-3,0,-3],[-3,3,0,-2,0,-3],[-2,2,0,-2,1,-2],[1,-1,0,1,0,2],[1,-1,0,1,0,1]] (target:=M2190) (by rfl) n2190
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,2] (by decide +kernel) (by rfl)
def M2696 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,0,-4),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2696 : R M2696 G := by
  apply branch u v required M2696 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,1],[1,0,1,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M2691) (by rfl) n2691
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,1],[1,-1,1,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M2693) (by rfl) n2693
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M2715 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,0,2,-2),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n2715 : R M2715 G := by
  apply branch u v required M2715 false P46
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,0,-1],[-1,1,0,1,0,-1],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2713) (by rfl) n2713
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M2737 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,4,-4,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,4,-4,0),(0,0,0,0,0,6,-4,0)]
theorem n2737 : R M2737 G := by
  apply branch u v required M2737 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,1],[-2,2,1,-2,0,0,1],[-1,1,0,0,0,0,0],[-2,2,0,-2,1,0,1],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,1],[-3,3,0,-3,0,0,2]] (target:=M2735) (by rfl) n2735
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,1] (by decide +kernel) (by rfl)
def M2796 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-6,2,2),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0)]
theorem n2796 : R M2796 G := by
  apply branch u v required M2796 false P47
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M2777) (by rfl) n2777
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M2787) (by rfl) n2787
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[1,0,0,-1,1,0]] (target:=M2795) (by rfl) n2795
def M2813 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,2,-2),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2813 : R M2813 G := by
  apply branch u v required M2813 false P80
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2806) (by rfl) n2806
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
def M2967 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n2967 : R M2967 G := by
  apply branch u v required M2967 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M2955) (by rfl) n2955
  · exact castRows u v required _ [[1,0,0,1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M2961) (by rfl) n2961
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M2961) (by rfl) n2961
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M2966) (by rfl) n2966
def M3135 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,-4,0,0)]
theorem n3135 : R M3135 G := by
  apply branch u v required M3135 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M3024) (by rfl) n3024
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M3077) (by rfl) n3077
  · exact castRows u v required _ [[-1,1,1,-1,-1],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[-2,0,2,-2,-1]] (target:=M3117) (by rfl) n3117
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M3131) (by rfl) n3131
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,1],[0,0,0,0,1]] (target:=M3134) (by rfl) n3134
def M3213 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-2,-2,2)]
theorem n3213 : R M3213 G := by
  apply branch u v required M3213 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[1,-1,1,0,1,0],[1,-1,1,0,0,1],[1,-1,1,0,0,0]] (target:=M3194) (by rfl) n3194
  · exact castRows u v required _ [[1,0,0,1,0,1],[1,-1,1,1,0,1],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M3195) (by rfl) n3195
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M3212) (by rfl) n3212
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
#print axioms n71
end Sun34.PaperC.Five
