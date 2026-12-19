import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8898 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n8898 : R M8898 G := by
  exact symmetry u v required M8898 M4208 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,-1],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,-1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n4208
def M8909 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n8909 : R M8909 G := by
  exact symmetry u v required M8909 M142 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-3,0,2,0],[-1,1,0,0,-1,0,1,0],[-1,0,1,0,-4,0,3,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-4,1,3,0],[0,0,0,0,-5,0,4,0]] (by rfl) n142
def M8934 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n8934 : R M8934 G := by
  exact symmetry u v required M8934 M1451 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-4,0,0,2],[-1,1,0,0,-2,0,0,1],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-5,0,0,2]] (by rfl) n1451
def M8964 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n8964 : R M8964 G := by
  apply branch u v required M8964 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,0,1,1,0],[2,-2,0,0,2,0,1],[1,-1,0,0,1,0,0]] (target:=M8963) (by rfl) n8963
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
def M8971 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,-2,2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n8971 : R M8971 G := by
  apply branch u v required M8971 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,1],[-1,1,-1,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M8970) (by rfl) n8970
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,0,0],[1,0,-1,0,1,-1,1],[0,0,0,0,0,0,1]] (target:=M8963) (by rfl) n8963
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,1] (by decide +kernel) (by rfl)
def M8975 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n8975 : R M8975 G := by
  exact symmetry u v required M8975 M6126 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-2],[0,1,0,0,0,0,4,-2],[0,0,0,1,0,0,1,-1],[0,0,1,0,0,0,2,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,3,-2],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n6126
def M8982 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n8982 : R M8982 G := by
  exact symmetry u v required M8982 M2283 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n2283
def M9015 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9015 : R M9015 G := by
  exact symmetry u v required M9015 M1702 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,1],[-1,0,1,0,-2,2,0,0],[-1,0,0,1,-1,1,0,0],[-1,1,0,0,-4,4,0,1],[0,0,0,0,-3,2,0,1],[0,0,0,0,-3,2,1,1],[0,0,0,0,-2,1,0,1],[0,0,0,0,-5,5,0,1]] (by rfl) n1702
def M9037 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9037 : R M9037 G := by
  exact symmetry u v required M9037 M5128 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,1],[-1,0,0,1,-1,0,1,0],[-1,1,0,0,-3,0,3,1],[-1,0,1,0,-4,0,4,1],[0,0,0,0,-4,0,3,1],[0,0,0,0,-3,0,2,1],[0,0,0,0,-5,1,4,1],[0,0,0,0,-5,0,5,1]] (by rfl) n5128
def M9046 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9046 : R M9046 G := by
  exact symmetry u v required M9046 M1626 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-4,0,0,2],[-1,1,0,0,-1,0,0,1],[-1,0,0,1,-2,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-4,1,0,1],[0,0,0,0,-5,0,0,2]] (by rfl) n1626
def M9075 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n9075 : R M9075 G := by
  apply branch u v required M9075 false P46
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,0,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,0,-1],[0,0,0,0,0,0,0,1]] (target:=M9066) (by rfl) n9066
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,1,1,1] (by decide +kernel) (by rfl)
def M9091 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-6),(0,0,0,0,0,4,0,-8)]
theorem n9091 : R M9091 G := by
  apply branch u v required M9091 false P30
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[2,0,0,0,2,-1,0],[2,0,0,0,2,-2,1],[1,0,0,0,1,-1,0]] (target:=M9090) (by rfl) n9090
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,0,1,0,0],[2,-2,2,0,0,1,0],[2,-2,2,0,0,0,1],[1,-1,1,0,0,0,0]] (target:=M9090) (by rfl) n9090
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M9098 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,0)]
theorem n9098 : R M9098 G := by
  apply branch u v required M9098 false P39
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,-1,0,0,0,1,0]] (target:=M9092) (by rfl) n9092
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,1],[0,0,0,0,0,0,1],[1,0,1,0,0,-1,1]] (target:=M9090) (by rfl) n9090
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,0]] (target:=M9097) (by rfl) n9097
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,-1]] (target:=M9092) (by rfl) n9092
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M9112 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n9112 : R M9112 G := by
  apply branch u v required M9112 false P7
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,0,0,2,0,-1,1],[0,0,0,0,0,1,0,0],[-1,0,0,0,-1,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9110) (by rfl) n9110
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,1,0,-1,1,0,0,1],[0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,0,0],[0,0,0,0,0,0,0,1]] (target:=M9110) (by rfl) n9110
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,1,-1] (by decide +kernel) (by rfl)
def M9124 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,0,-6)]
theorem n9124 : R M9124 G := by
  exact symmetry u v required M9124 M5924 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5924
def M9147 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n9147 : R M9147 G := by
  apply branch u v required M9147 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,1],[-2,0,0,0,-2,0,1]] (target:=M9138) (by rfl) n9138
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,-1],[-1,1,0,-1,1,0,-1],[-1,1,0,-1,0,1,-1],[-1,1,0,-1,0,0,0],[-2,2,0,-2,0,0,-1]] (target:=M9138) (by rfl) n9138
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-1,1,0,0,-1,0,0]] (target:=M9145) (by rfl) n9145
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M9160 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n9160 : R M9160 G := by
  apply branch u v required M9160 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,1],[-1,0,0,0,-1,0,0]] (target:=M9153) (by rfl) n9153
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,0],[-1,1,-1,0,1,-1,0],[-1,1,-1,0,0,0,0],[-1,1,-1,0,0,-1,1],[-1,1,-1,0,0,-1,0]] (target:=M9153) (by rfl) n9153
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,-1],[-2,2,0,0,-1,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,0,-1]] (target:=M9159) (by rfl) n9159
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M9175 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n9175 : R M9175 G := by
  apply branch u v required M9175 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,-1],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,-1],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,-1],[-2,2,-2,0,0,-1,-1],[-2,2,-2,0,0,-1,-2]] (target:=M9174) (by rfl) n9174
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M9110) (by rfl) n9110
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M9184 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n9184 : R M9184 G := by
  exact symmetry u v required M9184 M7117 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,1,-1],[0,0,1,0,0,1,-1],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,2,-1]] (by rfl) n7117
def M9187 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8)]
theorem n9187 : R M9187 G := by
  apply branch u v required M9187 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,1],[0,0,1,0,0,0,0],[-1,0,1,0,0,-1,1],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,-1,2],[-2,0,2,-2,0,-2,3]] (target:=M9174) (by rfl) n9174
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,1,-1,1,0],[1,0,0,-1,1,-1,1]] (target:=M9153) (by rfl) n9153
def M9229 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n9229 : R M9229 G := by
  apply branch u v required M9229 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,0],[0,0,1,0,0,0,0],[1,0,-1,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,0,0],[1,0,-1,0,1,-1,1],[2,0,-2,0,2,-2,1]] (target:=M9138) (by rfl) n9138
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M9153) (by rfl) n9153
def M9285 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,8,-2,-4),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,8,-4,-6),(0,0,0,0,0,12,-4,-8)]
theorem n9285 : R M9285 G := by
  apply branch u v required M9285 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,2,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,-1,0],[-1,0,0,1,0,-1,0],[-1,0,0,1,-1,0,0],[-1,0,0,1,-1,-1,1],[-2,0,0,2,-2,-2,1]] (target:=M7637) (by rfl) n7637
def M9294 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,4,-2,-2),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,4,-4,-4),(0,0,0,0,0,6,-2,-4)]
theorem n9294 : R M9294 G := by
  apply branch u v required M9294 false P15
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,3,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,0,-2,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,1],[0,0,1,0,0,0,0],[-1,0,0,2,-1,-1,0],[-1,0,0,1,0,-1,0],[-1,0,0,1,-1,0,0],[-2,0,0,2,-2,-1,1],[-2,0,0,2,-2,-1,0]] (target:=M9293) (by rfl) n9293
def M9319 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,2),(0,0,0,0,4,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n9319 : R M9319 G := by
  apply branch u v required M9319 false P72
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,-1,1,-1,0,1],[-1,1,-1,0,0,0,1],[1,-1,1,0,1,0,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9312) (by rfl) n9312
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9316) (by rfl) n9316
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M9351 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9351 : R M9351 G := by
  exact symmetry u v required M9351 M1551 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-4,4,0,2],[-1,0,1,0,-1,1,0,0],[-1,0,0,1,-3,3,0,1],[-1,1,0,0,-2,2,0,1],[0,0,0,0,-2,1,0,1],[0,0,0,0,-2,1,1,1],[0,0,0,0,-4,3,0,2],[0,0,0,0,-5,5,0,2]] (by rfl) n1551
def M9362 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9362 : R M9362 G := by
  exact symmetry u v required M9362 M4643 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,2,-1],[0,0,0,1,0,0,1,-1],[0,1,0,0,0,0,4,-1],[0,0,1,0,0,0,3,-1],[0,0,0,0,1,0,3,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,5,-1]] (by rfl) n4643
def M9380 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n9380 : R M9380 G := by
  exact symmetry u v required M9380 M5155 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-4,0,0,3],[-1,1,0,0,-1,0,0,1],[-1,0,1,0,-2,0,0,1],[-1,0,0,1,-3,0,0,2],[0,0,0,0,-2,0,0,1],[0,0,0,0,-4,1,0,2],[0,0,0,0,-5,0,1,2],[0,0,0,0,-5,0,0,3]] (by rfl) n5155
def M9437 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9437 : R M9437 G := by
  exact symmetry u v required M9437 M1527 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-2,0,0,2],[-1,1,0,0,-1,0,0,1],[-1,0,1,0,-4,0,0,3],[-1,0,0,1,-3,0,0,2],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,1,0,3],[0,0,0,0,-3,0,1,2],[0,0,0,0,-5,0,0,4]] (by rfl) n1527
def M9470 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,2),(0,0,0,1,-2,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9470 : R M9470 G := by
  apply branch u v required M9470 false P22
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,1],[-1,1,0,-1,1,0,1],[-1,1,0,-1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9462) (by rfl) n9462
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,1,0],[-1,0,1,-1,1,1,0],[-1,0,1,-1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9469) (by rfl) n9469
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M9487 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,0),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n9487 : R M9487 G := by
  apply branch u v required M9487 false P76
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,1,0],[-1,0,0,-1,1,1,-1],[-1,0,0,-1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9477) (by rfl) n9477
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,-1,1,0,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9485) (by rfl) n9485
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,1],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9477) (by rfl) n9477
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M9505 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9505 : R M9505 G := by
  exact symmetry u v required M9505 M142 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0,0,2],[-1,0,1,0,-3,0,0,2],[-1,1,0,0,-1,0,0,1],[-1,0,0,1,-4,0,0,3],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,0,1,3],[0,0,0,0,-4,1,0,3],[0,0,0,0,-5,0,0,4]] (by rfl) n142
def M9519 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,2,2,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n9519 : R M9519 G := by
  apply branch u v required M9519 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,-1,0],[-1,1,0,-1,1,-1,0],[-2,2,0,-2,0,-1,1],[-1,1,0,-1,0,-1,1],[-2,2,0,-2,0,-2,1]] (target:=M9518) (by rfl) n9518
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,-2,0] (by decide +kernel) (by rfl)
def M9523 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,6),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9523 : R M9523 G := by
  apply branch u v required M9523 false P8
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,1,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,-1,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M2227) (by rfl) n2227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,0,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,2,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,-8,0,-8,4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,0,4,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,8,0,-8,0,4,8,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,4,2,0,-4] (by decide +kernel) (by rfl)
def M9549 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,2,0,2),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,4,0,0)]
theorem n9549 : R M9549 G := by
  apply branch u v required M9549 false P63
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,-2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,0,2,0,-1],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[2,-2,0,0,2,0,-1]] (target:=M9544) (by rfl) n9544
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,-1,-1],[2,0,-2,0,2,-1,-1],[1,0,-1,0,1,-1,0],[2,0,-2,0,2,-2,-1]] (target:=M9548) (by rfl) n9548
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M9558 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,-8)]
theorem n9558 : R M9558 G := by
  apply branch u v required M9558 false P22
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,0,-1],[-1,1,-1,0,0,1,0,-1],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,0,0],[-1,1,-1,0,0,0,0,-1]] (target:=M1923) (by rfl) n1923
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,1,0] (by decide +kernel) (by rfl)
def M9598 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n9598 : R M9598 G := by
  apply branch u v required M9598 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9587) (by rfl) n9587
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9593) (by rfl) n9593
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9597) (by rfl) n9597
def M9619 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,-2)]
theorem n9619 : R M9619 G := by
  apply branch u v required M9619 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,0,1],[0,0,1,0,0,0,0,0],[1,-1,1,1,0,0,0,0],[3,-3,3,0,1,0,0,2],[2,-2,2,0,0,1,0,1],[2,-2,2,0,0,0,1,1],[1,-1,1,0,0,0,0,1],[4,-4,4,0,0,0,0,3]] (target:=M1923) (by rfl) n1923
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M9633 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,4),(0,0,0,0,0,0,0,10)]
theorem n9633 : R M9633 G := by
  apply branch u v required M9633 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-8,0,0,-8,4,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,-8,0,0,-8,0,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,0,4,-4,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,1]] (target:=M2227) (by rfl) n2227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,-4,0,4,-4,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,0,4,-2,-2] (by decide +kernel) (by rfl)
def M9650 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9650 : R M9650 G := by
  exact symmetry u v required M9650 M267 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,1,0,0],[-1,0,1,0,0,0,0],[-1,1,0,-1,1,0,0],[0,0,0,-1,1,0,0],[0,0,0,-1,1,1,0],[0,0,0,-1,2,0,0],[0,0,0,-1,0,0,1]] (by rfl) n267
def M9661 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n9661 : R M9661 G := by
  exact symmetry u v required M9661 M638 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,1,0,0,-4,0,0,3],[-1,0,0,1,-3,0,0,2],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,0,1,3],[0,0,0,0,-4,1,0,3],[0,0,0,0,-5,0,0,4]] (by rfl) n638
def M9714 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n9714 : R M9714 G := by
  apply branch u v required M9714 false P54
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M9700) (by rfl) n9700
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M9713) (by rfl) n9713
def M9721 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9721 : R M9721 G := by
  exact symmetry u v required M9721 M4643 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n4643
def M9734 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n9734 : R M9734 G := by
  exact symmetry u v required M9734 M5128 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,2,0,-2],[0,0,0,1,0,1,0,-1],[0,0,1,0,0,3,0,-2],[0,1,0,0,0,4,0,-3],[0,0,0,0,1,3,0,-2],[0,0,0,0,0,2,0,-1],[0,0,0,0,0,4,1,-3],[0,0,0,0,0,5,0,-3]] (by rfl) n5128
def M9766 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-8)]
theorem n9766 : R M9766 G := by
  apply branch u v required M9766 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,-1],[1,-1,0,0,1,0,1,-1],[1,-1,0,0,1,0,0,0],[1,-1,0,0,1,0,0,-1]] (target:=M2227) (by rfl) n2227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M9774 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n9774 : R M9774 G := by
  exact symmetry u v required M9774 M2895 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,0],[-1,1,0,0,-3,0,3,-1],[-1,0,0,1,-1,0,1,0],[-1,0,1,0,-4,0,4,-1],[0,0,0,0,-4,0,3,0],[0,0,0,0,-3,1,2,0],[0,0,0,0,-5,0,4,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n2895
def M9781 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9781 : R M9781 G := by
  exact symmetry u v required M9781 M4045 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,1],[0,0,0,1,0,1],[0,0,1,0,0,2],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n4045
def M9808 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n9808 : R M9808 G := by
  exact symmetry u v required M9808 M2262 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n2262
def M9813 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n9813 : R M9813 G := by
  apply branch u v required M9813 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,1],[-1,1,0,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M9812) (by rfl) n9812
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1]] (target:=M9153) (by rfl) n9153
#print axioms n8898
end Sun34.PaperC.Five
