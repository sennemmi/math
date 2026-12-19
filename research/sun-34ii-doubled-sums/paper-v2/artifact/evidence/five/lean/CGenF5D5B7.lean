import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M7805 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n7805 : R M7805 G := by
  exact symmetry u v required M7805 M5200 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,1],[0,0,0,1,0,0],[0,0,1,0,0,1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n5200
def M7818 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n7818 : R M7818 G := by
  apply branch u v required M7818 false P24
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,-1,0],[-2,2,0,0,-1,-1,0],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,-1,0],[0,0,0,0,0,0,1]] (target:=M7816) (by rfl) n7816
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M7860 : List V := [(1,0,0,0,0,-4,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-6,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n7860 : R M7860 G := by
  apply branch u v required M7860 false P48
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,1,-1,0],[-1,0,2,-1,1,-1,0],[-1,0,1,0,1,-1,0],[0,0,0,0,1,0,0],[-1,0,1,-1,1,-1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7855) (by rfl) n7855
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,1,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7858) (by rfl) n7858
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M7900 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,6,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n7900 : R M7900 G := by
  apply branch u v required M7900 false P78
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1,-1],[2,0,3,0,0,0,-2,-2],[0,0,0,1,0,0,0,0],[1,0,1,0,1,0,-1,-1],[2,0,2,0,0,1,-2,-2],[2,0,2,0,0,0,-1,-2],[3,0,3,0,0,0,-2,-2],[3,0,3,0,0,0,-2,-3]] (target:=M7899) (by rfl) n7899
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,-1,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,4,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,0,3,0] (by decide +kernel) (by rfl)
def M7912 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,0,-4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n7912 : R M7912 G := by
  apply branch u v required M7912 false P48
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7907) (by rfl) n7907
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7910) (by rfl) n7910
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M7924 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n7924 : R M7924 G := by
  apply branch u v required M7924 false P88
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,1],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,1],[-2,0,0,-2,1,1,2],[-1,0,0,-1,0,1,1],[-2,0,0,-2,0,1,2],[0,0,0,0,0,0,1]] (target:=M7921) (by rfl) n7921
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,-1,0] (by decide +kernel) (by rfl)
def M8007 : List V := [(1,0,0,0,0,-4,0,0),(0,0,1,0,0,-6,0,0),(0,0,0,1,0,-2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n8007 : R M8007 G := by
  apply branch u v required M8007 false P51
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8005) (by rfl) n8005
  · exact castRows u v required _ [[1,1,-1,1,1,0,-1],[1,0,0,1,1,0,-1],[1,0,-1,2,1,0,-1],[0,0,0,0,1,0,0],[1,0,-1,1,1,0,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8006) (by rfl) n8006
def M8028 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-4),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,6,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n8028 : R M8028 G := by
  apply branch u v required M8028 false P83
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,0,-1,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,-1,-1],[1,0,1,0,1,0,-1,-1],[0,0,0,1,0,0,0,0],[2,0,0,0,3,0,-2,-2],[2,0,0,0,2,1,-2,-2],[2,0,0,0,2,0,-1,-2],[3,0,0,0,3,0,-2,-2],[3,0,0,0,3,0,-2,-3]] (target:=M2800) (by rfl) n2800
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,4,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-4,4,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,-1,0] (by decide +kernel) (by rfl)
def M8042 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-4,0,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,0,-2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n8042 : R M8042 G := by
  apply branch u v required M8042 false P51
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8037) (by rfl) n8037
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8041) (by rfl) n8041
def M8067 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0),(0,0,0,0,0,0,0,2)]
theorem n8067 : R M8067 G := by
  apply branch u v required M8067 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,1],[1,-1,1,0,1,0,0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,1],[1,-1,0,0,1,0,1,1],[2,-2,0,0,2,0,1,2],[0,0,0,0,0,0,0,1]] (target:=M8066) (by rfl) n8066
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M8090 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8090 : R M8090 G := by
  apply branch u v required M8090 false P79
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[1,0,2,0,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,1,-1],[1,0,1,0,0,0,0],[2,0,2,0,0,0,-1]] (target:=M8087) (by rfl) n8087
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-1] (by decide +kernel) (by rfl)
def M8093 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8093 : R M8093 G := by
  exact symmetry u v required M8093 M859 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n859
def M8102 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8102 : R M8102 G := by
  apply branch u v required M8102 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M8096) (by rfl) n8096
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,0,2,-1,0],[2,0,0,0,2,-1,0],[2,0,0,0,2,-2,1],[1,0,0,0,1,-1,0]] (target:=M8099) (by rfl) n8099
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-1] (by decide +kernel) (by rfl)
def M8128 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n8128 : R M8128 G := by
  apply branch u v required M8128 false P48
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,-1],[1,1,0,0,1,-1,-1],[2,2,0,0,0,-1,-1],[1,1,0,0,0,-1,0],[2,2,0,0,0,-2,-1]] (target:=M8116) (by rfl) n8116
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0],[0,0,1,0,0,0,0],[-2,2,0,-1,0,0,0],[-3,3,0,-3,1,0,0],[-1,1,0,-1,0,1,0],[-4,4,0,-4,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M8119) (by rfl) n8119
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8125) (by rfl) n8125
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8135 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-8,2)]
theorem n8135 : R M8135 G := by
  apply branch u v required M8135 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,-2,0],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-2,1],[3,0,3,0,0,-3,1]] (target:=M8131) (by rfl) n8131
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M8145 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-8,2)]
theorem n8145 : R M8145 G := by
  apply branch u v required M8145 false P24
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1],[0,0,1,0,0,0,0],[2,2,0,1,0,-2,-1],[0,0,0,0,1,0,0],[2,2,0,0,0,-1,-1],[1,1,0,0,0,-1,0],[3,3,0,0,0,-3,-1]] (target:=M8139) (by rfl) n8139
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1],[0,0,1,0,0,0,0],[-2,2,0,-1,0,0,-1],[0,0,0,0,1,0,0],[-2,2,0,-2,0,1,-1],[-1,1,0,-1,0,0,0],[-3,3,0,-3,0,0,-1]] (target:=M8144) (by rfl) n8144
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
def M8190 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n8190 : R M8190 G := by
  apply branch u v required M8190 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8159) (by rfl) n8159
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8162) (by rfl) n8162
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,1,0],[-1,0,1,-1,0,1],[-1,0,1,-1,0,0]] (target:=M8184) (by rfl) n8184
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8188) (by rfl) n8188
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M8201 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n8201 : R M8201 G := by
  apply branch u v required M8201 false P39
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[0,0,1,0,0,0,0,0],[2,0,0,1,2,-2,0,0],[1,0,0,0,2,-1,0,0],[2,0,0,0,2,-1,0,0],[1,0,0,0,1,-1,1,0],[3,0,0,0,3,-3,0,1],[1,0,0,0,1,-1,0,0]] (target:=M8199) (by rfl) n8199
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M8225 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n8225 : R M8225 G := by
  exact symmetry u v required M8225 M6198 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,-2],[0,0,0,1,0,0],[0,0,1,0,0,-1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n6198
def M8243 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2)]
theorem n8243 : R M8243 G := by
  apply branch u v required M8243 false P61
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1],[-1,0,0,0,0,0,1],[-1,0,-1,1,0,0,1],[-2,0,-2,0,1,0,2],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,-1,0,0,0,1]] (target:=M8239) (by rfl) n8239
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,0],[-4,4,-3,0,0,0,0],[-2,2,-2,1,0,0,0],[-5,5,-5,0,1,0,0],[3,-3,3,0,0,1,0],[1,-1,1,0,0,0,1],[1,-1,1,0,0,0,0]] (target:=M8242) (by rfl) n8242
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M8269 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-4,2)]
theorem n8269 : R M8269 G := by
  apply branch u v required M8269 false P33
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,0,-1,1,0],[-1,0,0,0,-1,1,0],[-4,0,0,0,-4,2,1],[-2,0,0,0,-2,1,0]] (target:=M8267) (by rfl) n8267
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M8285 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n8285 : R M8285 G := by
  apply branch u v required M8285 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[0,0,1,0,0,0,0,0],[4,0,0,1,4,-4,0,1],[3,0,0,0,4,-3,0,1],[4,0,0,0,4,-3,0,1],[5,0,0,0,5,-5,1,2],[2,0,0,0,2,-2,0,1],[5,0,0,0,5,-5,0,2]] (target:=M8283) (by rfl) n8283
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,4,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M8324 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,2,0,-2,2),(0,0,0,1,2,0,0,-2),(0,0,0,0,4,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8324 : R M8324 G := by
  apply branch u v required M8324 false P119
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,-1],[0,0,1,0,0,0,0],[1,0,-1,1,1,-1,-1],[1,0,-1,0,2,-1,-1],[1,0,-1,0,1,0,-1],[2,0,-2,0,2,-1,-1],[2,0,-2,0,2,-1,-2]] (target:=M8321) (by rfl) n8321
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,0,1,-1,0],[1,0,0,-1,2,-1,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-1,1],[2,0,0,-2,2,-1,0]] (target:=M8323) (by rfl) n8323
def M8364 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n8364 : R M8364 G := by
  apply branch u v required M8364 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[1,0,2,0,0,-1,0],[0,0,0,1,0,0,0],[2,0,2,0,1,-2,0],[2,0,2,0,0,-1,0],[2,0,2,0,0,-2,1],[3,0,3,0,0,-3,1]] (target:=M8360) (by rfl) n8360
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,1] (by decide +kernel) (by rfl)
def M8380 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8380 : R M8380 G := by
  apply branch u v required M8380 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[1,0,1,0,0,-1,0]] (target:=M8376) (by rfl) n8376
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M8377) (by rfl) n8377
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8389 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n8389 : R M8389 G := by
  apply branch u v required M8389 false P39
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-2,0,1,0,-2,2,0],[1,0,0,1,1,-1,0],[-1,0,0,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,1,0]] (target:=M8386) (by rfl) n8386
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8396 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n8396 : R M8396 G := by
  apply branch u v required M8396 false P41
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,1,0],[1,0,0,0,2,-1,0],[2,0,0,0,2,-1,0],[2,0,0,0,2,-2,1],[1,0,0,0,1,-1,0]] (target:=M8394) (by rfl) n8394
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M8407 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,-2,0,0)]
theorem n8407 : R M8407 G := by
  apply branch u v required M8407 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M8405) (by rfl) n8405
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M8406) (by rfl) n8406
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
def M8430 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n8430 : R M8430 G := by
  apply branch u v required M8430 false P76
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,1,-1],[1,0,0,1,0,2,-1],[1,0,0,1,0,1,0],[2,0,0,2,0,2,-1]] (target:=M8425) (by rfl) n8425
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M8428) (by rfl) n8428
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
def M8434 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n8434 : R M8434 G := by
  apply branch u v required M8434 false P97
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,-1],[0,0,1,0,0,0,0],[2,0,2,1,0,2,-1],[1,0,1,0,1,1,-1],[-1,0,-1,0,0,0,0],[-1,0,-1,0,0,-1,1],[-2,0,-2,0,0,-2,1]] (target:=M8431) (by rfl) n8431
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M8432) (by rfl) n8432
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8436 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n8436 : R M8436 G := by
  exact symmetry u v required M8436 M6133 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n6133
def M8444 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n8444 : R M8444 G := by
  apply branch u v required M8444 false P32
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,0],[0,0,1,0,0,0,0,0],[3,0,0,4,0,-3,1,0],[4,0,0,4,1,-4,1,0],[4,0,0,4,0,-3,1,0],[2,0,0,2,0,-2,1,0],[5,0,0,5,0,-5,2,1],[5,0,0,5,0,-5,2,0]] (target:=M8441) (by rfl) n8441
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,0,4,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
def M8487 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,4,0,-2,0),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,-4,2)]
theorem n8487 : R M8487 G := by
  apply branch u v required M8487 false P88
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,0,0],[1,0,1,0,1,0,0],[2,0,2,0,0,1,0],[2,0,2,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M8478) (by rfl) n8478
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[0,0,1,0,0,0,0],[2,0,0,3,0,-1,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[3,0,0,3,0,-1,1],[3,0,0,3,0,-1,0]] (target:=M8483) (by rfl) n8483
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,-1],[2,-2,2,0,1,0,-2],[2,-2,2,0,0,1,-2],[3,-3,3,0,0,1,-2],[3,-3,3,0,0,1,-3]] (target:=M8485) (by rfl) n8485
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,0,2,0,0,-1],[1,-1,0,1,1,0,-1],[2,-2,0,2,0,1,-2],[2,-2,0,2,0,0,-1],[1,-1,0,1,0,0,-1]] (target:=M8478) (by rfl) n8478
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8490 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n8490 : R M8490 G := by
  apply branch u v required M8490 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,-9,0,0,9,-9,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,27,0,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,1,0,0],[-1,0,0,0,-1,1,0,1,0],[1,0,0,0,1,-1,0,0,0]] (target:=M8489) (by rfl) n8489
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,0,9,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,0,27,0,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,-4,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,7,0,-8,0,8,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-4,0] (by decide +kernel) (by rfl)
def M8540 : List V := [(1,0,0,0,0,-2,0,0),(0,1,0,0,0,-4,0,2),(0,0,1,0,0,-4,0,0),(0,0,0,1,0,-2,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n8540 : R M8540 G := by
  apply branch u v required M8540 false P97
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,0],[-2,0,-1,0,0,-2,0],[-2,0,-2,1,0,-2,0],[-1,0,-1,0,1,-1,0],[1,0,1,0,0,2,0],[-1,0,-1,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M8534) (by rfl) n8534
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M8538) (by rfl) n8538
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M8545 : List V := [(1,0,0,0,0,0,-2,2),(0,1,0,0,0,0,-8,6),(0,0,1,0,0,0,-6,4),(0,0,0,1,0,0,-4,4),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,-6,2)]
theorem n8545 : R M8545 G := by
  apply branch u v required M8545 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[-1,-1,1,0,0,1,-1],[-1,-1,0,1,0,1,-1],[-1,-1,0,0,1,1,-1],[0,0,0,0,0,1,0],[-1,-1,0,0,0,1,0],[-1,-1,0,0,0,1,-1]] (target:=M8541) (by rfl) n8541
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[-1,0,0,0,0,1,0],[-1,0,-1,1,0,1,0],[-1,0,-1,0,1,1,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,1,1],[-1,0,-1,0,0,1,0]] (target:=M8543) (by rfl) n8543
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M8555 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n8555 : R M8555 G := by
  apply branch u v required M8555 false P32
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,-1,0,0],[2,0,0,2,1,-2,0,0],[2,0,0,2,0,-1,0,0],[2,0,0,2,0,-2,1,0],[3,0,0,3,0,-3,0,1],[1,0,0,1,0,-1,0,0]] (target:=M8552) (by rfl) n8552
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,0,-4,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M8585 : List V := [(1,0,0,0,0,6,-2,-4),(0,1,0,0,0,8,-2,-6),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,10,-4,-8)]
theorem n8585 : R M8585 G := by
  apply branch u v required M8585 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,2,-1,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,0],[1,0,1,0,1,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,1,0],[2,0,0,0,2,0,1],[1,0,0,0,1,0,0]] (target:=M8580) (by rfl) n8580
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8603 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,4,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n8603 : R M8603 G := by
  apply branch u v required M8603 false P88
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M8601) (by rfl) n8601
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M8618 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,2),(0,0,1,0,2,0,-2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,-4,0)]
theorem n8618 : R M8618 G := by
  apply branch u v required M8618 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,-1],[-2,-2,1,0,0,1,-2],[-1,-1,0,1,0,0,-1],[-1,-1,0,0,1,0,-1],[-1,-1,0,0,0,1,-1],[-2,-2,0,0,0,1,-1],[-2,-2,0,0,0,1,-2]] (target:=M8611) (by rfl) n8611
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[-1,0,-1,1,0,0,0],[-1,0,-1,0,1,0,0],[-1,0,-1,0,0,1,0],[-1,0,-1,0,0,0,1],[-1,0,-1,0,0,0,0]] (target:=M8613) (by rfl) n8613
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M8636 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,2),(0,0,1,0,2,-2,0,0),(0,0,0,1,2,-4,0,2),(0,0,0,0,4,-2,0,0),(0,0,0,0,0,0,2,0)]
theorem n8636 : R M8636 G := by
  apply branch u v required M8636 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,0],[-2,2,-1,0,0,-1,0],[-1,1,-1,1,0,-1,0],[-1,1,-1,0,1,-1,0],[-1,1,-1,0,0,0,0],[-2,2,-2,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M8633) (by rfl) n8633
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,-1],[-1,1,0,1,-1,0,-1],[-1,1,0,0,0,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,-1],[0,0,0,0,0,0,1]] (target:=M8635) (by rfl) n8635
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
def M8645 : List V := [(1,0,0,0,0,4,-8,-2),(0,1,0,0,0,4,-12,-2),(0,0,1,0,0,2,-6,-2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-6,-2),(0,0,0,0,0,6,-14,-4)]
theorem n8645 : R M8645 G := by
  apply branch u v required M8645 false P59
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,1,-2],[1,1,1,0,0,1,-2],[2,2,0,1,0,2,-3],[3,3,0,0,1,3,-4],[2,2,0,0,0,3,-3],[1,1,0,0,0,1,-1],[3,3,0,0,0,3,-4]] (target:=M8640) (by rfl) n8640
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,3,-3,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0,-2],[4,0,-3,0,4,0,2],[2,0,-2,1,2,0,1],[3,0,-3,0,4,0,2],[2,0,-2,0,2,1,1],[7,0,-7,0,7,0,5],[3,0,-3,0,3,0,2]] (target:=M8644) (by rfl) n8644
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
def M8657 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,-2,2,0,0),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n8657 : R M8657 G := by
  apply branch u v required M8657 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[-1,1,-1,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8654) (by rfl) n8654
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M8666 : List V := [(1,0,0,0,0,-4,0,4),(0,1,0,0,0,-2,0,2),(0,0,1,0,0,-6,0,4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8666 : R M8666 G := by
  apply branch u v required M8666 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,0,2,0,0],[1,0,1,0,1,0,0],[2,0,0,1,2,0,0],[-1,0,0,0,0,0,0],[-2,0,0,0,-2,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0]] (target:=M7858) (by rfl) n7858
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M8673 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,2),(0,0,1,0,2,-2,0,0),(0,0,0,1,2,0,0,-2),(0,0,0,0,4,2,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8673 : R M8673 G := by
  apply branch u v required M8673 false P67
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,0,0],[1,0,-1,1,1,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,1,0],[1,0,-1,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M8670) (by rfl) n8670
  · exact castRows u v required _ [[1,1,0,-1,1,0,-1],[2,0,1,-2,2,1,-2],[1,0,0,0,1,0,-1],[1,0,0,-1,2,0,-1],[1,0,0,-1,1,1,-1],[2,0,0,-2,2,1,-2],[0,0,0,0,0,0,1]] (target:=M8672) (by rfl) n8672
def M8683 : List V := [(1,0,0,0,0,4,0,-6),(0,1,0,0,0,6,0,-10),(0,0,1,0,0,2,0,-4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,8,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n8683 : R M8683 G := by
  apply branch u v required M8683 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0,0],[-3,0,1,-3,0,0,0,0],[-1,0,0,0,0,0,0,0],[-1,0,0,-1,1,0,0,0],[-2,0,0,-2,0,1,0,0],[-3,0,0,-3,0,0,1,0],[-4,0,0,-4,0,0,1,1],[-4,0,0,-4,0,0,1,0]] (target:=M7899) (by rfl) n7899
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,2,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,1,0] (by decide +kernel) (by rfl)
def M8699 : List V := [(1,0,0,0,0,4,-4,0),(0,1,0,0,0,6,-6,0),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,8,-8,-2)]
theorem n8699 : R M8699 G := by
  apply branch u v required M8699 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,0],[-3,3,-2,0,0,0,0],[-1,1,-1,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,1,0],[-4,4,-4,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M8695) (by rfl) n8695
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,2,-1],[1,0,0,1,0,1,-1],[3,0,-3,4,0,3,-1],[-1,0,1,-1,1,-1,0],[2,0,-2,2,0,3,-1],[1,0,-1,1,0,1,0],[4,0,-4,4,0,4,-1]] (target:=M8697) (by rfl) n8697
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
def M8723 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8723 : R M8723 G := by
  apply branch u v required M8723 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,0,0,-1,0,1],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,0,0,1],[-1,0,1,-1,0,-1,1,1],[0,0,0,0,0,0,0,1],[-1,0,1,-1,0,-1,0,1]] (target:=M8722) (by rfl) n8722
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
#print axioms n7805
end Sun34.PaperC.Five
