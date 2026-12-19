import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M6752 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,-4,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0)]
theorem n6752 : R M6752 G := by
  apply branch u v required M6752 false P24
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,0,1,0],[-2,0,0,-1,0,1,0],[-2,0,0,-2,1,1,0],[-1,0,0,-1,0,1,0],[0,0,0,0,0,0,1],[-2,0,0,-2,0,1,0]] (target:=M6749) (by rfl) n6749
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-2,0,1,0,-2,1,0],[-2,0,0,1,-2,1,0],[-2,0,0,0,-1,1,0],[-1,0,0,0,-1,1,0],[0,0,0,0,0,0,1],[-2,0,0,0,-2,1,0]] (target:=M6750) (by rfl) n6750
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[-2,2,1,-2,0,-1,0],[-2,2,0,-1,0,-1,0],[-2,2,0,-2,1,-1,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,0,1],[-2,2,0,-2,0,-1,0]] (target:=M6750) (by rfl) n6750
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6772 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n6772 : R M6772 G := by
  apply branch u v required M6772 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,1,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6769) (by rfl) n6769
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M6797 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,-2,8,-4),(0,0,0,1,0,-2,6,-2),(0,0,0,0,2,0,-2,0)]
theorem n6797 : R M6797 G := by
  apply branch u v required M6797 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,2,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M6784) (by rfl) n6784
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[-1,1,-1,1,0,-1],[-1,1,-1,0,1,-1],[0,0,0,0,0,1],[-1,1,-1,0,0,-1]] (target:=M6793) (by rfl) n6793
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,0]] (target:=M6796) (by rfl) n6796
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,-1,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
def M6819 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n6819 : R M6819 G := by
  apply branch u v required M6819 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,-1],[1,0,0,1,0,1,-1],[1,0,-1,2,0,1,-1],[0,0,0,0,1,0,0],[1,0,-1,1,0,2,-1],[1,0,-1,1,0,1,0],[2,0,-2,2,0,2,-1]] (target:=M6818) (by rfl) n6818
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,1,-2] (by decide +kernel) (by rfl)
def M6852 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,0,0),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,-4,2,-2)]
theorem n6852 : R M6852 G := by
  apply branch u v required M6852 false P28
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,-1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M6837) (by rfl) n6837
  · exact castRows u v required _ [[1,1,1,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,-1],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M6846) (by rfl) n6846
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
def M6865 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,2,-6),(0,0,0,0,2,4,2,-8),(0,0,0,0,0,8,2,-10)]
theorem n6865 : R M6865 G := by
  apply branch u v required M6865 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0],[-3,0,1,-3,0,0,0],[-1,0,0,0,0,0,0],[-3,0,0,-3,1,0,0],[-2,0,0,-2,0,1,0],[-3,0,0,-3,0,0,1],[-4,0,0,-4,0,0,1]] (target:=M6862) (by rfl) n6862
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,-1],[1,0,1,-1,1,0,-1],[3,0,0,-2,3,0,-1],[1,0,0,-1,2,0,-1],[2,0,0,-2,2,1,-1],[1,0,0,-1,1,0,0],[4,0,0,-4,4,0,-1]] (target:=M6864) (by rfl) n6864
def M6927 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,0,-2,-4),(0,0,0,0,0,2,-2,0)]
theorem n6927 : R M6927 G := by
  apply branch u v required M6927 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,-1],[2,-2,1,2,0,0,-2],[0,0,0,1,0,0,0],[2,-2,0,2,1,0,-2],[2,-2,0,2,0,1,-2],[3,-3,0,3,0,1,-2],[3,-3,0,3,0,1,-3]] (target:=M6862) (by rfl) n6862
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,1,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[1,0,-1,1,0,1,0],[3,0,-3,3,0,2,1],[3,0,-3,3,0,2,0]] (target:=M6926) (by rfl) n6926
  · exact castRows u v required _ [[1,1,-1,0,1,0,0],[2,0,-1,0,2,0,0],[0,0,0,1,0,0,0],[2,0,-2,0,3,0,0],[2,0,-2,0,2,1,0],[3,0,-3,0,3,1,1],[3,0,-3,0,3,1,0]] (target:=M6862) (by rfl) n6862
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M6988 : List V := [(1,0,0,0,0,-4,2,0),(0,1,0,0,0,-10,4,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-2,0)]
theorem n6988 : R M6988 G := by
  apply branch u v required M6988 false P38
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-2,-2,1,0,0,2],[-1,-1,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,-1,0,0,0,1]] (target:=M6970) (by rfl) n6970
  · exact castRows u v required _ [[-1,1,-1,0,0,1],[-1,0,0,0,0,1],[-1,0,-1,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,1]] (target:=M6974) (by rfl) n6974
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,0,1,0]] (target:=M6986) (by rfl) n6986
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M7026 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,-2,0,-2)]
theorem n7026 : R M7026 G := by
  exact symmetry u v required M7026 M5392 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n5392
def M7035 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,-2,-2,0)]
theorem n7035 : R M7035 G := by
  apply branch u v required M7035 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M7032) (by rfl) n7032
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[-2,0,2,1,-2,1],[-1,0,1,0,0,0],[1,0,-1,0,1,0],[2,0,-2,0,2,-1]] (target:=M7034) (by rfl) n7034
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M7043 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-10,8)]
theorem n7043 : R M7043 G := by
  apply branch u v required M7043 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,0,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-4,0,0,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[1,-1,0,1,0,0,-1]] (target:=M7040) (by rfl) n7040
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[1,0,-1,1,0,0,0]] (target:=M7041) (by rfl) n7041
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
def M7071 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7071 : R M7071 G := by
  apply branch u v required M7071 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,0,0],[-1,0,1,-1,-1,0],[0,0,0,0,0,1]] (target:=M7068) (by rfl) n7068
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7069) (by rfl) n7069
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M7086 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-4,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7086 : R M7086 G := by
  exact symmetry u v required M7086 M4715 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,2],[0,0,1,0,0,1],[0,1,0,0,0,3],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n4715
def M7167 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n7167 : R M7167 G := by
  apply branch u v required M7167 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,2,-1],[1,0,0,-1,1,1,0],[2,0,0,-2,2,2,-1]] (target:=M7166) (by rfl) n7166
def M7239 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n7239 : R M7239 G := by
  exact symmetry u v required M7239 M2270 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-2,1],[0,0,1,0,0,0,0],[0,0,0,1,0,-3,1],[0,1,0,0,0,-1,0],[0,0,0,0,1,-3,1],[0,0,0,0,0,-3,2],[0,0,0,0,0,-5,3]] (by rfl) n2270
def M7269 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n7269 : R M7269 G := by
  apply branch u v required M7269 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,-1],[-2,0,-1,0,0,0,-1],[0,0,0,1,0,0,0],[-2,0,-2,0,1,0,-1],[-1,0,-1,0,0,1,-1],[-1,0,-1,0,0,0,0],[-2,0,-2,0,0,0,-1]] (target:=M7261) (by rfl) n7261
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,-3,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,-1],[1,0,0,1,0,1,-1],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,-1],[0,0,0,0,0,1,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,1,-1]] (target:=M7268) (by rfl) n7268
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M7276 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7276 : R M7276 G := by
  apply branch u v required M7276 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,1],[0,0,0,1,0,0],[-1,1,-1,0,0,1],[-1,1,-1,0,-1,1],[0,0,0,0,0,1]] (target:=M7068) (by rfl) n7068
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4967) (by rfl) n4967
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M7321 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n7321 : R M7321 G := by
  apply branch u v required M7321 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,-2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7314) (by rfl) n7314
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7319) (by rfl) n7319
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,1,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7301) (by rfl) n7301
def M7333 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-6,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,4,-8,2),(0,0,0,0,0,6,-10,4)]
theorem n7333 : R M7333 G := by
  apply branch u v required M7333 false P20
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0],[-2,2,-1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[-2,2,-2,0,0,1,0],[-3,3,-3,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M7325) (by rfl) n7325
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,-1],[1,0,0,0,1,0,-1],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,-1],[1,0,-1,0,1,1,-1],[1,0,-1,0,1,0,0],[3,0,-3,0,3,0,-1]] (target:=M7332) (by rfl) n7332
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M7380 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n7380 : R M7380 G := by
  apply branch u v required M7380 false P14
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M7369) (by rfl) n7369
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,-1],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M7377) (by rfl) n7377
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M7403 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,4,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,2,-2),(0,0,0,0,2,-2,2,-2)]
theorem n7403 : R M7403 G := by
  apply branch u v required M7403 false P105
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M7390) (by rfl) n7390
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[2,0,1,2,0,0],[0,0,0,1,0,0],[1,0,0,1,1,0],[1,0,0,1,0,1],[-1,0,0,-1,0,0]] (target:=M7397) (by rfl) n7397
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M7411 : List V := [(1,0,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7411 : R M7411 G := by
  exact symmetry u v required M7411 M7163 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,2],[0,0,1,0,0],[0,1,0,0,1],[0,0,0,1,-2],[0,0,0,0,-1]] (by rfl) n7163
def M7430 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-2,2,-2)]
theorem n7430 : R M7430 G := by
  apply branch u v required M7430 false P19
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M7418) (by rfl) n7418
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M7418) (by rfl) n7418
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M7428) (by rfl) n7428
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M7431 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n7431 : R M7431 G := by
  exact symmetry u v required M7431 M2076 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,-1],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2076
def M7449 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-6,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n7449 : R M7449 G := by
  exact symmetry u v required M7449 M5875 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,-1],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n5875
def M7472 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7472 : R M7472 G := by
  apply branch u v required M7472 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M7460) (by rfl) n7460
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M7471) (by rfl) n7471
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M7460) (by rfl) n7460
def M7498 : List V := [(1,0,0,0,0,-2,0,4),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7498 : R M7498 G := by
  apply branch u v required M7498 false P82
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1],[-1,0,0,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[0,0,0,0,0,1]] (target:=M7486) (by rfl) n7486
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7496) (by rfl) n7496
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M7542 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,-2,-2,0)]
theorem n7542 : R M7542 G := by
  apply branch u v required M7542 false P19
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[2,2,1,0,0,-1],[1,1,0,1,0,-1],[0,0,0,0,1,0],[1,1,0,0,0,0],[2,2,0,0,0,-1]] (target:=M7516) (by rfl) n7516
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M7525) (by rfl) n7525
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M7532) (by rfl) n7532
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[-2,2,1,0,-2,-1],[-1,1,0,1,-1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M7541) (by rfl) n7541
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,1] (by decide +kernel) (by rfl)
def M7543 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2)]
theorem n7543 : R M7543 G := by
  exact symmetry u v required M7543 M2246 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n2246
def M7578 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n7578 : R M7578 G := by
  apply branch u v required M7578 false P19
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,0,-3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,2,-1],[-1,0,1,-1,0,1,0],[-2,0,2,-2,0,2,-1]] (target:=M7577) (by rfl) n7577
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,1] (by decide +kernel) (by rfl)
def M7602 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,6,-10,4)]
theorem n7602 : R M7602 G := by
  apply branch u v required M7602 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1],[0,0,1,0,0,0,0],[-2,0,2,-1,0,2,-1],[0,0,0,0,1,0,0],[-2,0,2,-2,0,3,-1],[-1,0,1,-1,0,1,0],[-3,0,3,-3,0,3,-1]] (target:=M7594) (by rfl) n7594
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0],[-1,0,1,1,-1,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[2,0,0,-2,2,1,0],[3,0,0,-3,3,0,1],[1,0,0,-1,1,0,0]] (target:=M7601) (by rfl) n7601
def M7618 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2)]
theorem n7618 : R M7618 G := by
  apply branch u v required M7618 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M7605) (by rfl) n7605
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,1,-1,0,0,0]] (target:=M7616) (by rfl) n7616
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,-1]] (target:=M7605) (by rfl) n7605
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M7749 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,0,-2)]
theorem n7749 : R M7749 G := by
  apply branch u v required M7749 false P59
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[0,0,0,0,0,1],[1,0,0,0,1,-1]] (target:=M7732) (by rfl) n7732
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,0],[0,0,0,0,0,1]] (target:=M7739) (by rfl) n7739
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M7747) (by rfl) n7747
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M7769 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,0,-2)]
theorem n7769 : R M7769 G := by
  apply branch u v required M7769 false P31
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M7755) (by rfl) n7755
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[0,0,0,0,0,1]] (target:=M7763) (by rfl) n7763
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[0,0,1,0,0,0],[1,0,0,0,1,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M7768) (by rfl) n7768
def M7804 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-4,0,6),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7804 : R M7804 G := by
  apply branch u v required M7804 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1],[0,0,1,0,0,0],[-1,0,0,0,0,1],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[0,0,0,0,0,1]] (target:=M7790) (by rfl) n7790
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7803) (by rfl) n7803
def M7808 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n7808 : R M7808 G := by
  apply branch u v required M7808 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7805) (by rfl) n7805
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,0],[1,0,-1,1,0,0],[0,0,0,0,0,1]] (target:=M7805) (by rfl) n7805
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M7807) (by rfl) n7807
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M7826 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,-6,0,8),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7826 : R M7826 G := by
  exact symmetry u v required M7826 M5977 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5977
def M7835 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7835 : R M7835 G := by
  exact symmetry u v required M7835 M3747 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,0,1],[0,0,0,1,0]] (by rfl) n3747
def M7913 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,0,0,2,-2)]
theorem n7913 : R M7913 G := by
  apply branch u v required M7913 false P95
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,1],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[-1,0,0,0,-1,1],[0,0,0,0,0,1]] (target:=M7892) (by rfl) n7892
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[1,-1,0,1,1,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M7903) (by rfl) n7903
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-2,0,3,0,-2,0],[-1,0,1,1,-1,0],[-3,0,3,0,-2,0],[1,0,-1,0,1,1],[1,0,-1,0,1,0]] (target:=M7912) (by rfl) n7912
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M7977 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7977 : R M7977 G := by
  apply branch u v required M7977 false P15
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7934) (by rfl) n7934
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7951) (by rfl) n7951
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7976) (by rfl) n7976
def M8043 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-4,0,6),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,0,0,2,-2)]
theorem n8043 : R M8043 G := by
  apply branch u v required M8043 false P90
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,1],[-1,0,-1,1,0,1],[-1,0,-1,0,1,1],[-1,0,-1,0,0,1],[0,0,0,0,0,1]] (target:=M8025) (by rfl) n8025
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[0,0,0,0,0,1]] (target:=M8033) (by rfl) n8033
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[3,0,-2,0,3,0],[1,0,-1,1,1,0],[2,0,-2,0,3,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M8042) (by rfl) n8042
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0] (by decide +kernel) (by rfl)
def M8070 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n8070 : R M8070 G := by
  apply branch u v required M8070 false P43
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[1,0,1,0,-1,0]] (target:=M8057) (by rfl) n8057
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8068) (by rfl) n8068
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8092 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,0,0)]
theorem n8092 : R M8092 G := by
  apply branch u v required M8092 false P37
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M8077) (by rfl) n8077
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M8081) (by rfl) n8081
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M8090) (by rfl) n8090
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M8077) (by rfl) n8077
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0] (by decide +kernel) (by rfl)
def M8213 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-2,0,-2)]
theorem n8213 : R M8213 G := by
  apply branch u v required M8213 false P21
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M8202) (by rfl) n8202
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[1,-1,0,1,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M8212) (by rfl) n8212
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,0,1,1],[1,-1,0,1,1,1],[-1,1,0,0,0,-1],[0,0,0,0,0,1],[-1,1,0,0,-1,-1]] (target:=M7805) (by rfl) n7805
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
def M8224 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,-4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n8224 : R M8224 G := by
  exact symmetry u v required M8224 M6149 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,-1],[0,1,0,0,0,-2],[0,0,0,1,0,2],[0,0,1,0,0,0],[0,0,0,0,1,1],[0,0,0,0,0,-1]] (by rfl) n6149
def M8293 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,-2,2),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-4,2)]
theorem n8293 : R M8293 G := by
  apply branch u v required M8293 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,-1,0],[1,-1,0,1,1,0,0],[-1,1,0,-1,0,0,0],[-2,2,0,-2,0,-1,1],[-2,2,0,-2,0,-1,0]] (target:=M8292) (by rfl) n8292
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
def M8300 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,10,0,-8),(0,0,0,0,2,-4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n8300 : R M8300 G := by
  apply branch u v required M8300 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,1,0],[1,0,0,-1,1,0,0],[1,0,0,-1,1,-1,0],[0,0,0,0,0,0,1]] (target:=M8299) (by rfl) n8299
def M8397 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,-2,0,0)]
theorem n8397 : R M8397 G := by
  apply branch u v required M8397 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M827) (by rfl) n827
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[-3,3,1,0,-3,0],[0,0,0,1,0,0],[-2,2,0,0,-1,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M8389) (by rfl) n8389
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[2,0,-1,0,2,-2],[-1,0,1,1,-1,1],[1,0,-1,0,2,-1],[0,0,0,0,0,1],[1,0,-1,0,1,-1]] (target:=M4959) (by rfl) n4959
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M8396) (by rfl) n8396
#print axioms n6752
end Sun34.PaperC.Five
