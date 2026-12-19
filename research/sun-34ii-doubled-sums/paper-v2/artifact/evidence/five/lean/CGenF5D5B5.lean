import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5916 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,-4,2)]
theorem n5916 : R M5916 G := by
  apply branch u v required M5916 false P49
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[1,1,0,0,0,0,-1]] (target:=M5911) (by rfl) n5911
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M5935 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n5935 : R M5935 G := by
  apply branch u v required M5935 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,-1],[0,0,1,0,0,0,0,0],[3,0,0,4,0,-3,0,-1],[4,0,0,4,1,-4,0,-1],[4,0,0,4,0,-3,0,-1],[3,0,0,3,0,-3,1,-1],[1,0,0,1,0,-1,0,0],[5,0,0,5,0,-5,0,-1]] (target:=M5932) (by rfl) n5932
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,9,-1,0,-8,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
def M5951 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n5951 : R M5951 G := by
  apply branch u v required M5951 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0],[-1,0,1,-1,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,0,0],[2,0,0,2,0,1,0],[3,0,0,3,0,0,1],[1,0,0,1,0,0,0]] (target:=M5947) (by rfl) n5947
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M5967 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,2,-4)]
theorem n5967 : R M5967 G := by
  apply branch u v required M5967 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[0,0,1,0,0,0,0],[2,0,2,1,0,-1,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-1,1],[-2,0,-2,0,0,1,0]] (target:=M5961) (by rfl) n5961
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,0,2,-1,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[-1,0,0,0,-1,1,0]] (target:=M5964) (by rfl) n5964
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[-1,0,1,-1,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[1,0,-1,1,0,0,0]] (target:=M5964) (by rfl) n5964
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M5974 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,8,-6),(0,0,0,0,0,0,10,-6)]
theorem n5974 : R M5974 G := by
  apply branch u v required M5974 false P108
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,0,0],[2,0,1,0,2,0,0,0],[3,0,0,1,3,0,0,0],[0,0,0,0,1,0,0,0],[2,0,0,0,2,1,0,0],[3,0,0,0,3,0,1,0],[3,0,0,0,3,0,0,1],[1,0,0,0,1,0,0,0]] (target:=M5973) (by rfl) n5973
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M5986 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n5986 : R M5986 G := by
  apply branch u v required M5986 false P41
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[4,0,1,0,4,-4,0,0],[0,0,0,1,0,0,0,0],[3,0,0,0,4,-3,0,0],[4,0,0,0,4,-3,0,0],[2,0,0,0,2,-2,1,0],[4,0,0,0,4,-4,0,1],[5,0,0,0,5,-5,0,1]] (target:=M5984) (by rfl) n5984
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-4,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,7,-1,-6,0,0,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,6,0,0,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M5997 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4)]
theorem n5997 : R M5997 G := by
  apply branch u v required M5997 false P20
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,1,-1],[1,-1,0,1,0,2,-1],[1,-1,0,1,0,1,0],[2,-2,0,2,0,2,-1]] (target:=M5956) (by rfl) n5956
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-2,2,0,0,-2,0,1]] (target:=M5956) (by rfl) n5956
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,1,0]] (target:=M5996) (by rfl) n5996
def M6009 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,2,6),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,10)]
theorem n6009 : R M6009 G := by
  apply branch u v required M6009 false P25
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,1,-1,0,0,1],[0,0,0,0,0,0,0,1]] (target:=M6008) (by rfl) n6008
def M6017 : List V := [(1,0,0,0,0,4,-4,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,2,-4,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,6,-4,0),(0,0,0,0,0,0,0,2)]
theorem n6017 : R M6017 G := by
  apply branch u v required M6017 false P60
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,-1,0],[3,0,-2,3,0,3,-1,0],[3,0,-3,4,0,3,-1,0],[2,0,-2,2,1,2,-1,0],[2,0,-2,2,0,3,-1,0],[1,0,-1,1,0,1,0,0],[3,0,-3,3,0,3,-1,0],[0,0,0,0,0,0,0,1]] (target:=M6016) (by rfl) n6016
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,-2,0,2] (by decide +kernel) (by rfl)
def M6073 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,0,1,2,-2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n6073 : R M6073 G := by
  apply branch u v required M6073 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,1,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[-2,0,0,-2,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6065) (by rfl) n6065
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,1,0],[-1,1,0,0,0,1,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6067) (by rfl) n6067
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6072) (by rfl) n6072
def M6148 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,8,0,-6),(0,0,0,1,0,2,0,0),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n6148 : R M6148 G := by
  apply branch u v required M6148 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,0],[1,0,2,0,0,-1,0,0],[2,0,2,1,0,-2,0,0],[0,0,0,0,1,0,0,0],[2,0,2,0,0,-1,0,0],[3,0,3,0,0,-3,1,0],[1,0,1,0,0,-1,0,1],[1,0,1,0,0,-1,0,0]] (target:=M6144) (by rfl) n6144
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M6156 : List V := [(1,0,0,0,0,4,2,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,4,4,-6),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,2,-8)]
theorem n6156 : R M6156 G := by
  apply branch u v required M6156 false P46
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,-1],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,-1],[2,0,0,2,1,-2,-1],[2,0,0,2,0,-1,-1],[1,0,0,1,0,-1,0],[3,0,0,3,0,-3,-1]] (target:=M6153) (by rfl) n6153
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6163 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,-2,0)]
theorem n6163 : R M6163 G := by
  apply branch u v required M6163 false P102
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,-1,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,0,1],[-1,0,-1,0,0,0,0]] (target:=M6159) (by rfl) n6159
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M6200 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,4,0,-4)]
theorem n6200 : R M6200 G := by
  apply branch u v required M6200 false P13
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,-1],[-1,0,0,0,0,0],[1,0,0,1,1,-1],[1,0,0,1,0,0],[2,0,0,2,0,-1]] (target:=M6182) (by rfl) n6182
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,2,0,0,-1],[-1,1,-1,1,0,0],[1,-1,1,0,1,-1],[1,-1,1,0,0,0],[2,-2,2,0,0,-1]] (target:=M6182) (by rfl) n6182
  · exact castRows u v required _ [[1,0,0,1,0,0],[2,-2,1,2,0,-1],[0,0,0,1,0,0],[1,-1,0,1,1,-1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M6191) (by rfl) n6191
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M6198) (by rfl) n6198
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M6223 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n6223 : R M6223 G := by
  exact symmetry u v required M6223 M5725 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-3],[0,0,1,0,0,0,1],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-7],[0,0,0,0,0,0,-1]] (by rfl) n5725
def M6232 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n6232 : R M6232 G := by
  exact symmetry u v required M6232 M6144 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,1,0,0,0,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,2,-1]] (by rfl) n6144
def M6249 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0)]
theorem n6249 : R M6249 G := by
  apply branch u v required M6249 false P48
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,-1,0,0,0,0,1,0]] (target:=M6247) (by rfl) n6247
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M6282 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,2)]
theorem n6282 : R M6282 G := by
  apply branch u v required M6282 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,3,-3,0,3,0],[-2,0,1,2,-2,0,2,0],[0,0,0,1,0,0,0,0],[-1,0,0,1,0,0,1,0],[-1,0,0,1,-1,1,1,0],[0,0,0,0,0,0,1,0],[-3,0,0,3,-3,0,3,1],[-4,0,0,4,-4,0,4,1]] (target:=M3935) (by rfl) n3935
def M6303 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,4,-2,0,2),(0,0,0,0,6,-2,0,0),(0,0,0,0,0,0,2,2)]
theorem n6303 : R M6303 G := by
  apply branch u v required M6303 false P85
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[-2,-2,1,0,0,0,2],[0,0,0,1,0,0,0],[-2,-2,0,0,1,0,2],[-2,-2,0,0,0,1,2],[-3,-3,0,0,0,1,3],[0,0,0,0,0,0,1]] (target:=M6285) (by rfl) n6285
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6315 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n6315 : R M6315 G := by
  exact symmetry u v required M6315 M4064 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,-1],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n4064
def M6323 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n6323 : R M6323 G := by
  exact symmetry u v required M6323 M5131 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5131
def M6353 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,6,0,-2,0),(0,0,0,1,8,0,-2,-2),(0,0,0,0,10,0,-2,-2),(0,0,0,0,0,2,0,0)]
theorem n6353 : R M6353 G := by
  apply branch u v required M6353 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,0],[1,-1,1,0,1,0,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,0,0]] (target:=M6349) (by rfl) n6349
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
def M6361 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,-2,2),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,2,-4,2),(0,0,0,0,0,4,-6,4)]
theorem n6361 : R M6361 G := by
  apply branch u v required M6361 false P11
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[-1,0,0,-1,0,1,0],[-2,0,0,-2,0,0,1],[-1,0,0,-1,0,0,0]] (target:=M6357) (by rfl) n6357
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
def M6380 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,6,0,-2,-2),(0,0,0,0,0,4,0,-2)]
theorem n6380 : R M6380 G := by
  apply branch u v required M6380 false P47
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,5,-4,0,0,1,2],[1,-1,2,0,0,-1,-1],[-3,3,-3,1,0,1,1],[-1,1,-1,0,1,0,0],[-2,2,-2,0,0,1,1],[-3,3,-3,0,0,1,2],[-6,6,-6,0,0,2,3]] (target:=M6378) (by rfl) n6378
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6385 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,6,-6),(0,0,0,0,0,2,8,-8),(0,0,0,0,0,0,10,-8)]
theorem n6385 : R M6385 G := by
  apply branch u v required M6385 false P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,-3,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,0],[-2,0,1,0,-2,0,0,0],[-3,0,0,1,-3,0,0,0],[-1,0,0,0,0,0,0,0],[-3,0,0,0,-3,1,0,0],[-4,0,0,0,-4,0,1,0],[-4,0,0,0,-4,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M5973) (by rfl) n5973
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,-3,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M6409 : List V := [(1,0,0,0,0,4,2,-2),(0,1,0,0,0,6,4,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,2,-4),(0,0,0,0,2,4,2,-4),(0,0,0,0,0,8,4,-6)]
theorem n6409 : R M6409 G := by
  apply branch u v required M6409 false P93
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,2,-3],[1,0,2,0,0,1,-2],[3,0,3,1,0,3,-4],[1,0,1,0,1,1,-2],[2,0,2,0,0,3,-3],[1,0,1,0,0,1,-1],[4,0,4,0,0,4,-5]] (target:=M6405) (by rfl) n6405
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6411 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,-2),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-4)]
theorem n6411 : R M6411 G := by
  exact symmetry u v required M6411 M5512 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,-1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,-1]] (by rfl) n5512
def M6439 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n6439 : R M6439 G := by
  apply branch u v required M6439 false P42
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[0,0,1,0,0,0,0],[-2,0,-2,1,0,2,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-2,1],[1,0,1,0,0,-1,0]] (target:=M6435) (by rfl) n6435
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M6451 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n6451 : R M6451 G := by
  apply branch u v required M6451 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-2],[1,0,2,0,0,-1,1,0,-2],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-2],[1,0,1,0,0,-1,1,1,-2],[-1,0,-1,0,0,1,-1,0,2]] (target:=M6247) (by rfl) n6247
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,-9,0,9,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,0,27,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,27,0,0,0,27,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,9,0,0,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
def M6469 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4)]
theorem n6469 : R M6469 G := by
  apply branch u v required M6469 false P59
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,1],[-1,0,1,0,-1,0,1],[-1,0,0,1,-1,0,1],[-1,0,0,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,0,1]] (target:=M6467) (by rfl) n6467
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M6482 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n6482 : R M6482 G := by
  apply branch u v required M6482 false P42
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,4,0,0,-4,0,3],[0,0,1,0,0,0,0,0],[3,0,3,1,0,-3,0,2],[1,0,1,0,1,-1,0,0],[1,0,1,0,0,0,0,0],[2,0,2,0,0,-2,1,1],[1,0,1,0,0,-1,0,1],[5,0,5,0,0,-5,0,4]] (target:=M6478) (by rfl) n6478
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,2,-1] (by decide +kernel) (by rfl)
def M6492 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,6,2,-8)]
theorem n6492 : R M6492 G := by
  apply branch u v required M6492 false P46
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,-1,-1],[-1,0,0,0,0,1,0],[-2,0,0,-2,1,2,0],[0,0,0,0,0,1,0],[1,0,0,1,0,-1,0],[-3,0,0,-3,0,3,1]] (target:=M6489) (by rfl) n6489
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6509 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,-10,8)]
theorem n6509 : R M6509 G := by
  apply branch u v required M6509 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-2,1],[1,0,1,0,0,-1,0]] (target:=M6503) (by rfl) n6503
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[2,0,0,2,0,-2,1],[1,0,0,1,0,-1,0]] (target:=M6505) (by rfl) n6505
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0] (by decide +kernel) (by rfl)
def M6528 : List V := [(1,0,0,0,0,4,2,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,2,-8)]
theorem n6528 : R M6528 G := by
  apply branch u v required M6528 false P27
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1],[0,0,1,0,0,0,0],[-1,-1,0,1,0,1,0],[0,0,0,0,1,0,0],[2,2,0,0,0,-1,-1],[1,1,0,0,0,-1,0],[3,3,0,0,0,-3,-1]] (target:=M6524) (by rfl) n6524
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1],[-3,3,1,-3,0,0,-1],[-2,2,0,-1,0,0,-1],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,0],[-1,1,0,-1,0,0,0],[3,-3,0,3,0,0,1]] (target:=M6526) (by rfl) n6526
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-2] (by decide +kernel) (by rfl)
def M6538 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,-4),(0,0,0,0,0,0,10,-4)]
theorem n6538 : R M6538 G := by
  apply branch u v required M6538 false P69
  apply ten
  · exact castRows u v required _ [[-2,-1,0,0,0,0,2,0],[-2,-2,1,0,0,0,2,0],[-2,-2,0,1,0,0,2,0],[-1,-1,0,0,1,0,1,0],[0,0,0,0,0,1,0,0],[-2,-2,0,0,0,0,3,0],[-2,-2,0,0,0,0,2,1],[-1,-1,0,0,0,0,1,0]] (target:=M6536) (by rfl) n6536
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,0,0] (by decide +kernel) (by rfl)
def M6552 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0)]
theorem n6552 : R M6552 G := by
  apply branch u v required M6552 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,8,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-9,8,0,0,0,-8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,0,-1],[3,0,1,-3,3,3,0,-1],[4,0,0,-3,4,4,0,-1],[4,0,0,-4,5,4,0,-1],[4,0,0,-4,4,5,0,-1],[1,0,0,-1,1,1,1,-1],[1,0,0,-1,1,1,0,0],[5,0,0,-5,5,5,0,-1]] (target:=M6551) (by rfl) n6551
def M6633 : List V := [(1,0,0,0,0,0,0,-8),(0,1,0,0,0,0,0,-12),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4)]
theorem n6633 : R M6633 G := by
  apply branch u v required M6633 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-1,0,-2,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,-4,0,0,0,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0,-1],[2,0,-1,0,2,2,0,-2],[1,0,-1,1,1,1,0,-1],[1,0,-1,0,2,1,0,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,1,0,-1]] (target:=M6632) (by rfl) n6632
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
def M6644 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n6644 : R M6644 G := by
  apply branch u v required M6644 false P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[-1,0,-1,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,1,0],[1,0,1,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M6637) (by rfl) n6637
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,1,0],[1,0,-1,1,1,1,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,0,0],[-1,0,1,0,-1,-1,1],[-1,0,1,0,-1,-1,0]] (target:=M6643) (by rfl) n6643
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,1,0],[1,0,0,0,1,1,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,1,-1,-1,1],[-1,0,0,1,-1,-1,0]] (target:=M6637) (by rfl) n6637
def M6658 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,2,0,-4,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,4,0,4,-8),(0,0,0,0,0,2,2,-4)]
theorem n6658 : R M6658 G := by
  apply branch u v required M6658 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,0,1,0],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,1,0],[-1,0,0,-1,0,1,0],[0,0,0,0,0,0,1],[-2,0,0,-2,0,1,0]] (target:=M6656) (by rfl) n6656
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,1],[-1,1,0,0,0,0,1],[-1,1,0,-1,1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,0,-1,0,0,1]] (target:=M6657) (by rfl) n6657
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,-1,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M6666 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,0,-2)]
theorem n6666 : R M6666 G := by
  apply branch u v required M6666 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-2,0,1,0,-2,1,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[0,0,0,0,0,0,1],[2,0,0,0,2,-1,0]] (target:=M6664) (by rfl) n6664
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0] (by decide +kernel) (by rfl)
def M6686 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n6686 : R M6686 G := by
  apply branch u v required M6686 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[4,0,5,0,0,-4,0,-3],[3,0,3,1,0,-3,0,-2],[1,0,1,0,1,-1,0,-1],[5,0,5,0,0,-4,0,-3],[4,0,4,0,0,-4,1,-3],[2,0,2,0,0,-2,0,-1],[5,0,5,0,0,-5,0,-3]] (target:=M6682) (by rfl) n6682
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,7,-1,-6,0,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,-1,6,-6,0,0,3] (by decide +kernel) (by rfl)
def M6692 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n6692 : R M6692 G := by
  apply branch u v required M6692 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[2,0,1,0,2,-2,0,0],[0,0,0,1,0,0,0,0],[1,0,0,0,2,-1,0,0],[2,0,0,0,2,-1,0,0],[1,0,0,0,1,-1,1,0],[3,0,0,0,3,-3,0,1],[1,0,0,0,1,-1,0,0]] (target:=M6690) (by rfl) n6690
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-5,0,0,0,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,4,0,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M6712 : List V := [(1,0,0,0,0,0,8,-8),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,14,-16),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,10,-12),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,18,-20)]
theorem n6712 : R M6712 G := by
  apply branch u v required M6712 false P40
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,2,-1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,4,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,0,4,0,4,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0,-1],[5,0,-4,5,0,0,0,-3],[4,0,-4,5,0,0,0,-3],[7,0,-7,7,1,0,0,-4],[8,0,-8,8,0,1,0,-5],[3,0,-3,3,0,0,1,-2],[2,0,-2,2,0,0,0,-1],[9,0,-9,9,0,0,0,-5]] (target:=M6711) (by rfl) n6711
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-3,2,0,2,1] (by decide +kernel) (by rfl)
def M6768 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n6768 : R M6768 G := by
  apply branch u v required M6768 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,1,0],[0,0,1,0,0,0,0,0],[-2,0,2,-1,0,-2,2,1],[-1,0,1,-1,1,-1,1,0],[-1,0,1,-1,0,0,1,0],[0,0,0,0,0,0,1,0],[-1,0,1,-1,0,-1,1,1],[-2,0,2,-2,0,-2,2,1]] (target:=M6766) (by rfl) n6766
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M6789 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,8,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-6)]
theorem n6789 : R M6789 G := by
  apply branch u v required M6789 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,-1,1,0,0,0],[3,0,0,-2,3,0,0,0],[2,0,0,-2,3,0,0,0],[3,0,0,-3,3,1,0,0],[1,0,0,-1,1,0,1,0],[3,0,0,-3,3,0,0,1],[1,0,0,-1,1,0,0,0]] (target:=M6788) (by rfl) n6788
def M6795 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n6795 : R M6795 G := by
  exact symmetry u v required M6795 M2491 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,4,-1],[0,0,1,0,0,0,0],[0,1,0,0,0,2,-1],[0,0,0,1,0,1,-1],[0,0,0,0,1,1,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,5,-1]] (by rfl) n2491
def M6803 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n6803 : R M6803 G := by
  exact symmetry u v required M6803 M6133 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n6133
def M6840 : List V := [(1,0,0,0,0,6,0,2),(0,1,0,0,0,2,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,8,0,2),(0,0,0,0,0,0,2,0)]
theorem n6840 : R M6840 G := by
  apply branch u v required M6840 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,-3,3,-3,0,0],[1,0,1,-1,1,-1,0,0],[1,0,0,0,1,-1,0,0],[2,0,0,-2,3,-2,0,0],[1,0,0,-1,1,0,0,0],[3,0,0,-3,3,-3,1,0],[0,0,0,0,0,0,0,1],[4,0,0,-4,4,-4,1,0]] (target:=M6247) (by rfl) n6247
#print axioms n5916
end Sun34.PaperC.Five
