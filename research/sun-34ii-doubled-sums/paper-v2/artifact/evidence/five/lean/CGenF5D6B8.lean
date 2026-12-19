import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M10866 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,0,0)]
theorem n10866 : R M10866 G := by
  apply branch u v required M10866 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,-1,0,1,0,1],[-1,-1,0,0,1,1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M10845) (by rfl) n10845
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M10855) (by rfl) n10855
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[0,0,1,0,0,0],[-2,2,0,1,-2,0],[-2,2,0,0,-1,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M10865) (by rfl) n10865
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M10869 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6)]
theorem n10869 : R M10869 G := by
  exact symmetry u v required M10869 M2430 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,1],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n2430
def M10885 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,-14,12)]
theorem n10885 : R M10885 G := by
  apply branch u v required M10885 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[2,0,0,2,0,0,1],[1,0,0,1,0,0,0]] (target:=M10876) (by rfl) n10876
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[1,-1,0,1,0,0,-1]] (target:=M10878) (by rfl) n10878
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,0,1,1,-1],[1,-1,0,0,1,0,0],[1,-1,0,0,1,0,-1]] (target:=M10884) (by rfl) n10884
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,0,0],[1,0,-1,1,0,-1,1],[1,0,-1,1,0,-1,0]] (target:=M10884) (by rfl) n10884
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,1,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,0,0],[2,0,-2,0,2,-2,1],[1,0,-1,0,1,-1,0]] (target:=M10876) (by rfl) n10876
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M10943 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n10943 : R M10943 G := by
  apply branch u v required M10943 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[4,0,5,0,0,-4,0,-2],[3,0,3,1,0,-3,0,-2],[1,0,1,0,1,-1,0,-1],[5,0,5,0,0,-4,0,-2],[2,0,2,0,0,-2,1,-1],[3,0,3,0,0,-3,0,-1],[5,0,5,0,0,-5,0,-2]] (target:=M10939) (by rfl) n10939
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,-4,2] (by decide +kernel) (by rfl)
def M10996 : List V := [(1,0,0,0,0,8,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,6,0,0),(0,0,0,1,0,6,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,10,0,0),(0,0,0,0,0,0,2,0)]
theorem n10996 : R M10996 G := by
  apply branch u v required M10996 false P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,-4,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,-3,0,3,0,-2,3],[2,0,-1,0,2,0,-1,2],[1,0,-1,1,1,0,-1,1],[1,0,-1,0,2,0,-1,1],[2,0,-2,0,2,1,-1,2],[3,0,-3,0,3,0,-1,3],[0,0,0,0,0,0,0,1],[5,0,-5,0,5,0,-2,5]] (target:=M10995) (by rfl) n10995
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
def M11046 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,-4,4)]
theorem n11046 : R M11046 G := by
  apply branch u v required M11046 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M11030) (by rfl) n11030
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,1],[1,0,0,1,0,0]] (target:=M11041) (by rfl) n11041
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
def M11057 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,4,0),(0,0,0,0,2,0,-4,2)]
theorem n11057 : R M11057 G := by
  apply branch u v required M11057 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M11053) (by rfl) n11053
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
def M11088 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,2,-6),(0,0,1,0,0,0,2,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-8)]
theorem n11088 : R M11088 G := by
  apply branch u v required M11088 false P57
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,1,-1],[2,2,0,1,0,2,-1],[2,2,0,0,1,2,-1],[2,2,0,0,0,3,-1],[1,1,0,0,0,1,0],[2,2,0,0,0,2,-1]] (target:=M11071) (by rfl) n11071
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,0,0,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,2,0,-1,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,0,1]] (target:=M11086) (by rfl) n11086
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M11104 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-4,0,0)]
theorem n11104 : R M11104 G := by
  apply branch u v required M11104 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[2,0,-2,2,0,1],[1,0,-1,1,0,0]] (target:=M11100) (by rfl) n11100
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[2,0,-2,0,2,1],[1,0,-1,0,1,0]] (target:=M11101) (by rfl) n11101
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M11103) (by rfl) n11103
def M11120 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n11120 : R M11120 G := by
  exact symmetry u v required M11120 M8555 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,3,-2],[0,0,0,1,0,1,-1],[0,1,0,0,0,2,-1],[0,0,1,0,0,4,-3],[0,0,0,0,1,2,-2],[0,0,0,0,0,3,-2],[0,0,0,0,0,5,-3]] (by rfl) n8555
def M11129 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,2,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4)]
theorem n11129 : R M11129 G := by
  apply branch u v required M11129 false P11
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [7,8,0,0,-1,-4,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[-1,0,0,0,0,0,0],[2,0,2,1,0,-1,-1],[2,0,2,0,1,-1,-1],[3,0,3,0,0,-1,-1],[2,0,2,0,0,-1,0],[4,0,4,0,0,-2,-1]] (target:=M11126) (by rfl) n11126
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,0,-1],[1,0,0,2,0,0,-1],[1,0,0,1,1,0,-1],[1,0,0,1,0,1,-1],[-1,0,0,-1,0,0,1]] (target:=M11100) (by rfl) n11100
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-9,10,0,-9,-1,-5,12] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,1,-2],[1,-1,0,1,1,1,-2],[1,-1,0,0,2,1,-2],[1,-1,0,0,1,2,-2],[-1,1,0,0,-1,-1,2]] (target:=M11100) (by rfl) n11100
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-5,1,0,5,-6,-3,2] (by decide +kernel) (by rfl)
def M11140 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2)]
theorem n11140 : R M11140 G := by
  apply branch u v required M11140 false P50
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[1,1,1,0,0,-1,-1],[0,0,0,1,0,0,0],[-2,-2,0,0,1,1,2],[1,1,0,0,0,0,-1],[0,0,0,0,0,0,1],[-2,-2,0,0,0,1,2]] (target:=M11134) (by rfl) n11134
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M11164 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,-4),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n11164 : R M11164 G := by
  exact symmetry u v required M11164 M2394 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,1,0],[-1,0,1,0,3,0],[-1,1,0,0,4,0],[-1,0,0,1,2,0],[0,0,0,0,-1,0],[0,0,0,0,-1,1]] (by rfl) n2394
def M11171 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n11171 : R M11171 G := by
  exact symmetry u v required M11171 M6644 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,2],[-1,0,1,0,-3,3],[-1,1,0,0,-4,4],[-1,0,0,1,-3,2],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n6644
def M11178 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n11178 : R M11178 G := by
  exact symmetry u v required M11178 M3224 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,1],[0,1,0,0,0,1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n3224
def M11185 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,-2,0)]
theorem n11185 : R M11185 G := by
  apply branch u v required M11185 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,0,0],[1,-1,1,0,0,0,-1]] (target:=M11184) (by rfl) n11184
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,0,4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M11216 : List V := [(1,0,0,0,0,8,-4,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,10,-6,0)]
theorem n11216 : R M11216 G := by
  apply branch u v required M11216 false P43
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,-2],[-4,4,1,0,-4,0,-3],[-1,1,0,1,-1,0,-1],[-1,1,0,0,0,0,-1],[-3,3,0,0,-3,1,-2],[-2,2,0,0,-2,0,-1],[-5,5,0,0,-5,0,-3]] (target:=M11214) (by rfl) n11214
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M11244 : List V := [(1,0,0,0,0,-2,2,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,0)]
theorem n11244 : R M11244 G := by
  apply branch u v required M11244 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M11227) (by rfl) n11227
  · exact castRows u v required _ [[1,0,0,1,0,0],[-1,1,1,-1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,0]] (target:=M11233) (by rfl) n11233
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,0]] (target:=M11233) (by rfl) n11233
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[2,0,1,-2,2,0],[1,0,0,0,1,0],[1,0,0,-1,2,0],[1,0,0,-1,1,1],[-1,0,0,1,-1,0]] (target:=M11243) (by rfl) n11243
def M11245 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,2,0)]
theorem n11245 : R M11245 G := by
  exact symmetry u v required M11245 M11227 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0],[-1,0,1,0,-1,-1],[-1,1,0,0,-1,0],[-1,0,0,1,-1,-1],[0,0,0,0,-1,-1],[0,0,0,0,-2,-1]] (by rfl) n11227
def M11306 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,4,0,0)]
theorem n11306 : R M11306 G := by
  exact symmetry u v required M11306 M3024 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,0],[-1,1,0,0,0],[-1,0,1,0,0],[-1,0,0,1,0],[0,0,0,0,-1]] (by rfl) n3024
def M11315 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n11315 : R M11315 G := by
  exact symmetry u v required M11315 M10876 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,3,0,-1],[-1,0,1,0,1,0,-1],[-1,1,0,0,0,0,0],[-1,0,0,1,4,0,-2],[0,0,0,0,2,0,-1],[0,0,0,0,3,1,-2],[0,0,0,0,5,0,-2]] (by rfl) n10876
#print axioms n10866
end Sun34.PaperC.Five
