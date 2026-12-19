import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M10908 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,4,2,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,0,-6)]
theorem n10908 : R M10908 G := by
  apply branch u v required M10908 false P7
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,1],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-3,3,0,0,-3,0,2]] (target:=M10901) (by rfl) n10901
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,0]] (target:=M10907) (by rfl) n10907
def M10917 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,6,0,-6,0),(0,0,0,0,0,2,0,-2)]
theorem n10917 : R M10917 G := by
  apply branch u v required M10917 false P7
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,1],[0,0,1,0,0,0,0],[-2,2,0,1,-2,0,2],[-2,2,0,0,-1,0,2],[-2,2,0,0,-2,1,2],[0,0,0,0,0,0,1],[-3,3,0,0,-3,1,3]] (target:=M10915) (by rfl) n10915
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,0],[-1,0,0,1,0,0,0],[-2,0,0,2,-2,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,0]] (target:=M10916) (by rfl) n10916
def M10918 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,6,0,-6,0),(0,0,0,0,0,2,2,-4)]
theorem n10918 : R M10918 G := by
  exact symmetry u v required M10918 M6871 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,1],[0,1,0,0,0,-1],[0,0,0,1,0,2],[0,0,0,0,1,3],[0,0,0,0,0,1]] (by rfl) n6871
def M10924 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n10924 : R M10924 G := by
  exact symmetry u v required M10924 M1923 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-1,0,1,0],[-1,1,0,0,-2,0,1,0],[-1,0,1,0,-4,0,2,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-5,0,2,0]] (by rfl) n1923
def M10955 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-4,0)]
theorem n10955 : R M10955 G := by
  apply branch u v required M10955 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M10952) (by rfl) n10952
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,1],[2,0,-2,0,2,1]] (target:=M10953) (by rfl) n10953
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M10964 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n10964 : R M10964 G := by
  exact symmetry u v required M10964 M987 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-2,2,0,1],[-1,0,1,0,-3,3,0,1],[-1,0,0,1,-4,4,0,1],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-4,3,0,1],[0,0,0,0,-4,3,1,1],[0,0,0,0,-3,2,0,1],[0,0,0,0,-5,5,0,1]] (by rfl) n987
def M10983 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-6,0)]
theorem n10983 : R M10983 G := by
  apply branch u v required M10983 false P7
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1,0],[1,0,0,1,0,-1,0],[2,0,-2,3,0,-2,1],[2,0,-2,2,1,-2,1],[2,0,-2,2,0,-1,1],[1,0,-1,1,0,-1,1],[3,0,-3,3,0,-3,2]] (target:=M10976) (by rfl) n10976
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-1,0,1,1,-1,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-2,0,0,2,-2,0,1],[-1,0,0,1,-1,0,0]] (target:=M10982) (by rfl) n10982
def M11007 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n11007 : R M11007 G := by
  exact symmetry u v required M11007 M1349 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-4,4,0,0],[-1,0,0,1,-3,3,0,0],[-1,0,1,0,-2,2,0,0],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-2,1,0,0],[0,0,0,0,-2,1,0,1],[0,0,0,0,-3,2,0,0],[0,0,0,0,-5,5,-1,0]] (by rfl) n1349
def M11082 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n11082 : R M11082 G := by
  exact symmetry u v required M11082 M2513 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,4,-1],[0,0,0,1,0,0,1,-1],[0,1,0,0,0,0,2,-1],[0,0,1,0,0,0,3,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,5,-1]] (by rfl) n2513
def M11116 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,2,-2,-4),(0,0,0,0,0,4,-2,-2)]
theorem n11116 : R M11116 G := by
  apply branch u v required M11116 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,-1,0],[-1,0,1,1,-1,-1,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-1,0,1,0,-1,-1,1],[-2,0,2,0,-2,-2,1]] (target:=M11115) (by rfl) n11115
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,-1,1] (by decide +kernel) (by rfl)
def M11126 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n11126 : R M11126 G := by
  exact symmetry u v required M11126 M10833 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,-1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n10833
def M11141 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n11141 : R M11141 G := by
  exact symmetry u v required M11141 M5178 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n5178
def M11150 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n11150 : R M11150 G := by
  exact symmetry u v required M11150 M376 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-4,0,3,0],[-1,1,0,0,-2,0,1,0],[-1,0,0,1,-1,0,1,0],[-1,0,1,0,-3,0,2,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,1,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-5,0,3,0]] (by rfl) n376
def M11207 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-4,0)]
theorem n11207 : R M11207 G := by
  apply branch u v required M11207 false P7
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,2,-1],[1,-1,1,0,0,1,0],[1,-1,1,0,0,1,-1]] (target:=M11200) (by rfl) n11200
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,0],[1,-1,0,1,0,0,1],[1,-1,0,1,0,0,0]] (target:=M11202) (by rfl) n11202
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,2,-1],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,1,-1]] (target:=M11202) (by rfl) n11202
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M11206) (by rfl) n11206
def M11253 : List V := [(1,0,0,0,0,2,2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,0,0)]
theorem n11253 : R M11253 G := by
  apply branch u v required M11253 false P7
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,1],[0,0,0,0,0,0,1],[-1,1,-1,0,0,-1,1]] (target:=M11200) (by rfl) n11200
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,0],[0,0,0,0,0,0,1],[-1,1,0,0,-1,0,0]] (target:=M11250) (by rfl) n11250
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,0,1],[0,0,0,0,0,0,1],[1,0,-1,1,0,-1,1]] (target:=M11250) (by rfl) n11250
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,0]] (target:=M11252) (by rfl) n11252
def M11285 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n11285 : R M11285 G := by
  exact symmetry u v required M11285 M1923 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,3,0,-2],[0,0,0,1,0,1,0,-1],[0,0,1,0,0,2,0,-2],[0,1,0,0,0,4,0,-3],[0,0,0,0,1,2,0,-2],[0,0,0,0,0,2,0,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,5,0,-3]] (by rfl) n1923
def M11303 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,8,0)]
theorem n11303 : R M11303 G := by
  apply branch u v required M11303 false P62
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,-1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11297) (by rfl) n11297
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11302) (by rfl) n11302
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11297) (by rfl) n11297
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
#print axioms n10908
end Sun34.PaperC.Five
