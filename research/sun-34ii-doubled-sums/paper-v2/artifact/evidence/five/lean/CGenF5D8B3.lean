import CGenF5Level7
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M10945 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-2,-2,0)]
theorem n10945 : R M10945 G := by
  apply branch u v required M10945 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M10930) (by rfl) n10930
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[-1,0,1,0,0,-1],[-1,0,1,-1,1,-1],[1,0,-1,1,0,2],[1,0,-1,1,0,1]] (target:=M10930) (by rfl) n10930
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,1],[2,0,-2,0,2,1]] (target:=M10944) (by rfl) n10944
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M10968 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,-2,4,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,4,2,-6,0)]
theorem n10968 : R M10968 G := by
  apply branch u v required M10968 false P84
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-2,0,-2,1,0,1],[-2,0,-2,0,1,1],[-1,0,-1,0,0,1],[-2,0,-2,0,0,1]] (target:=M10958) (by rfl) n10958
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-2,2,-2,1,0,0],[-1,1,-1,0,1,0],[3,-3,3,0,0,1],[1,-1,1,0,0,0]] (target:=M10967) (by rfl) n10967
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,-1] (by decide +kernel) (by rfl)
def M11011 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-8,10,0),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,2,-4,0)]
theorem n11011 : R M11011 G := by
  apply branch u v required M11011 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1],[-1,0,0,0,0,1],[-1,0,-1,1,0,1],[-1,0,-1,0,1,1],[0,0,0,0,0,1],[-1,0,-1,0,0,1]] (target:=M11000) (by rfl) n11000
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1],[-2,0,1,0,-2,2],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[0,0,0,0,0,1],[-1,0,0,0,-1,1]] (target:=M11009) (by rfl) n11009
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-2,2,-1,0,0,0],[-1,1,-1,1,0,0],[-1,1,-1,0,1,0],[0,0,0,0,0,1],[-1,1,-1,0,0,0]] (target:=M11009) (by rfl) n11009
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0] (by decide +kernel) (by rfl)
def M11123 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,4,0,0,-2),(0,0,0,1,4,0,-2,0),(0,0,0,0,0,4,-2,-2)]
theorem n11123 : R M11123 G := by
  apply branch u v required M11123 false P23
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[1,0,0,1,0,1],[0,0,0,0,0,1]] (target:=M11116) (by rfl) n11116
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[1,0,1,-1,1,-1],[2,0,0,-1,2,-1],[2,0,0,-2,3,-1],[-1,0,0,1,-1,1],[0,0,0,0,0,1]] (target:=M11122) (by rfl) n11122
def M11156 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,2,-4),(0,0,1,0,4,0,2,-4),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,4,0,-4)]
theorem n11156 : R M11156 G := by
  apply branch u v required M11156 false P22
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[0,0,0,0,0,1]] (target:=M11129) (by rfl) n11129
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,0]] (target:=M11153) (by rfl) n11153
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M11175 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n11175 : R M11175 G := by
  apply branch u v required M11175 false P32
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M11170) (by rfl) n11170
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[1,0,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M11171) (by rfl) n11171
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0] (by decide +kernel) (by rfl)
def M11218 : List V := [(1,0,0,0,0,-2,2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,2,-2,0)]
theorem n11218 : R M11218 G := by
  apply branch u v required M11218 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[3,3,1,0,0,0],[2,2,0,1,0,0],[2,2,0,0,1,0],[1,1,0,0,0,1],[-1,-1,0,0,0,0]] (target:=M11192) (by rfl) n11192
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[1,0,0,0,1,0]] (target:=M11207) (by rfl) n11207
  · exact castRows u v required _ [[1,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M11216) (by rfl) n11216
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M11273 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,-1,0,0,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n11273 : R M11273 G := by
  apply branch u v required M11273 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,0,0],[0,0,0,0,0,1],[1,1,0,0,-1,0]] (target:=M11270) (by rfl) n11270
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,1,-1],[-1,0,0,0,1,-1],[-1,0,0,-1,1,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M11192) (by rfl) n11192
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[-1,1,-1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M11271) (by rfl) n11271
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,1],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M11270) (by rfl) n11270
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
def M11291 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n11291 : R M11291 G := by
  apply branch u v required M11291 false P50
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,-1,0,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11287) (by rfl) n11287
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11289) (by rfl) n11289
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11287) (by rfl) n11287
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M11317 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,2),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0)]
theorem n11317 : R M11317 G := by
  apply branch u v required M11317 false P57
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,-6,-1,0,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,0,-4,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,6,-7,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M11311) (by rfl) n11311
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[3,0,1,-3,3,0,0],[2,0,0,-1,2,0,0],[1,0,0,-1,2,0,0],[3,0,0,-3,3,1,0],[4,0,0,-4,4,0,1],[5,0,0,-5,5,0,1]] (target:=M11316) (by rfl) n11316
def M11324 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,2,-4,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,-2,2,0)]
theorem n11324 : R M11324 G := by
  exact symmetry u v required M11324 M11261 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n11261
#print axioms n10945
end Sun34.PaperC.Five
