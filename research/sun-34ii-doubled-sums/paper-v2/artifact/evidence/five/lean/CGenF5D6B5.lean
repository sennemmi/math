import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M7163 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7163 : R M7163 G := by
  apply branch u v required M7163 false P59
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7142) (by rfl) n7142
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7154) (by rfl) n7154
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7162) (by rfl) n7162
def M7166 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n7166 : R M7166 G := by
  exact symmetry u v required M7166 M5872 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,2,-1],[0,0,1,0,0,0,0],[0,1,0,0,0,4,-1],[0,0,0,1,0,3,-1],[0,0,0,0,1,3,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,5,-1]] (by rfl) n5872
def M7196 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,4,0),(0,0,0,0,2,-2,2,-2)]
theorem n7196 : R M7196 G := by
  apply branch u v required M7196 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,-1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M7183) (by rfl) n7183
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,1,-1],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M7192) (by rfl) n7192
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M5951) (by rfl) n5951
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M7183) (by rfl) n7183
def M7232 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,-2,2,-2)]
theorem n7232 : R M7232 G := by
  apply branch u v required M7232 false P51
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M7210) (by rfl) n7210
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M7219) (by rfl) n7219
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-1,1,0,0,-1,-1]] (target:=M7219) (by rfl) n7219
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-1,0,1,0,-1,-1]] (target:=M7230) (by rfl) n7230
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,1] (by decide +kernel) (by rfl)
def M7235 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4)]
theorem n7235 : R M7235 G := by
  exact symmetry u v required M7235 M5916 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5916
def M7261 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n7261 : R M7261 G := by
  exact symmetry u v required M7261 M4983 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,3,-2],[0,0,0,1,0,4,-3],[0,1,0,0,0,1,-1],[0,0,1,0,0,2,-1],[0,0,0,0,1,2,-2],[0,0,0,0,0,3,-2],[0,0,0,0,0,5,-3]] (by rfl) n4983
def M7271 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n7271 : R M7271 G := by
  exact symmetry u v required M7271 M6469 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,1],[0,0,0,1,0,2],[0,0,1,0,0,1],[0,1,0,0,0,2],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n6469
def M7304 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n7304 : R M7304 G := by
  apply branch u v required M7304 false P34
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[1,1,1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M7285) (by rfl) n7285
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1],[1,0,1,1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M7293) (by rfl) n7293
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M7301) (by rfl) n7301
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,1,0,1],[1,0,-1,1,0,0]] (target:=M7285) (by rfl) n7285
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M7314 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n7314 : R M7314 G := by
  apply branch u v required M7314 false P23
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,0,-3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,-1],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,0,-1]] (target:=M7313) (by rfl) n7313
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M7332 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n7332 : R M7332 G := by
  apply branch u v required M7332 false P33
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,0,3,-3,0,-2],[4,0,1,0,4,-4,0,-2],[0,0,0,1,0,0,0,0],[1,0,0,0,2,-1,0,-1],[2,0,0,0,2,-1,0,-1],[5,0,0,0,5,-5,1,-2],[3,0,0,0,3,-3,0,-1],[5,0,0,0,5,-5,0,-2]] (target:=M7330) (by rfl) n7330
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M7358 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,4)]
theorem n7358 : R M7358 G := by
  apply branch u v required M7358 false P39
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[-1,1,-1,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7348) (by rfl) n7348
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7356) (by rfl) n7356
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M7369 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,-6,4),(0,0,0,0,2,4,-6,2),(0,0,0,0,0,6,-8,4)]
theorem n7369 : R M7369 G := by
  apply branch u v required M7369 false P45
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,-1],[-1,1,1,-1,0,0,-1],[0,0,0,1,0,0,0],[-1,1,0,-1,1,0,-1],[-1,1,0,-1,0,1,-1],[-1,1,0,-1,0,0,0],[-3,3,0,-3,0,0,-1]] (target:=M7367) (by rfl) n7367
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M7390 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-4,2)]
theorem n7390 : R M7390 G := by
  apply branch u v required M7390 false P23
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,-1],[-1,0,1,-1,0,1,-1],[-2,0,2,-2,0,0,-1],[-1,0,1,-1,0,0,-1]] (target:=M7388) (by rfl) n7388
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
def M7428 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-4,-2)]
theorem n7428 : R M7428 G := by
  apply branch u v required M7428 false P16
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,2,-1],[3,-3,1,3,0,3,-1],[0,0,0,1,0,0,0],[1,-1,0,1,1,1,-1],[1,-1,0,1,0,2,-1],[1,-1,0,1,0,1,0],[3,-3,0,3,0,3,-1]] (target:=M7426) (by rfl) n7426
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M7433 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n7433 : R M7433 G := by
  exact symmetry u v required M7433 M2243 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n2243
def M7460 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n7460 : R M7460 G := by
  exact symmetry u v required M7460 M3224 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,1],[0,0,1,0,0,1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n3224
def M7496 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,-4,0,8),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7496 : R M7496 G := by
  apply branch u v required M7496 false P86
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,1],[-2,0,-1,0,0,-2,2],[-2,0,-2,1,0,-2,2],[0,0,0,0,1,0,0],[1,0,1,0,0,2,-1],[-1,0,-1,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M7491) (by rfl) n7491
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,0],[2,-2,3,0,0,2,0],[2,-2,2,1,0,2,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7493) (by rfl) n7493
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M7515 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7515 : R M7515 G := by
  apply branch u v required M7515 false P13
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M7513) (by rfl) n7513
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,1,0,0],[0,0,0,0,0,1]] (target:=M7514) (by rfl) n7514
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M7516 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n7516 : R M7516 G := by
  exact symmetry u v required M7516 M2243 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,-1],[0,0,1,0,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n2243
def M7558 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,-2,0,-2)]
theorem n7558 : R M7558 G := by
  apply branch u v required M7558 false P13
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M7555) (by rfl) n7555
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M7556) (by rfl) n7556
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,-1] (by decide +kernel) (by rfl)
def M7577 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n7577 : R M7577 G := by
  exact symmetry u v required M7577 M5232 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-3,0],[0,0,1,0,0,0,0],[0,0,0,1,0,-1,0],[0,1,0,0,0,-2,0],[0,0,0,0,1,-2,0],[0,0,0,0,0,-4,1],[0,0,0,0,0,-5,1]] (by rfl) n5232
def M7580 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7580 : R M7580 G := by
  exact symmetry u v required M7580 M7174 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,2],[0,0,0,1,0,0],[0,0,1,0,0,1],[0,1,0,0,0,-1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n7174
def M7594 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n7594 : R M7594 G := by
  exact symmetry u v required M7594 M5368 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-2,0],[0,0,0,1,0,0,0],[0,0,1,0,0,-3,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-3,0],[0,0,0,0,0,-1,0],[0,0,0,0,0,-5,1]] (by rfl) n5368
def M7605 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,2)]
theorem n7605 : R M7605 G := by
  exact symmetry u v required M7605 M2183 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,-1],[0,0,0,1,0,0],[0,1,0,0,0,1],[0,0,1,0,0,-2],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n2183
def M7687 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7687 : R M7687 G := by
  apply branch u v required M7687 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7663) (by rfl) n7663
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7673) (by rfl) n7673
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7681) (by rfl) n7681
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M7739 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n7739 : R M7739 G := by
  apply branch u v required M7739 false P78
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,0,1]] (target:=M7735) (by rfl) n7735
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M7736) (by rfl) n7736
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,2] (by decide +kernel) (by rfl)
def M7768 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7768 : R M7768 G := by
  exact symmetry u v required M7768 M7154 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,2],[0,0,0,1,0,0],[0,0,1,0,0,1],[0,1,0,0,0,-1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n7154
def M7803 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,-4,0,8),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7803 : R M7803 G := by
  apply branch u v required M7803 false P88
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,-1,1],[0,0,1,0,0,0,0],[-2,0,0,1,-2,-2,2],[-2,0,0,0,-1,-2,2],[1,0,0,0,1,2,-1],[-1,0,0,0,-1,-1,1],[0,0,0,0,0,0,1]] (target:=M7797) (by rfl) n7797
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1,0],[0,0,1,0,0,0,0],[2,-2,0,1,2,2,0],[2,-2,0,0,3,2,0],[-1,1,0,0,-1,0,0],[1,-1,0,0,1,1,0],[0,0,0,0,0,0,1]] (target:=M7801) (by rfl) n7801
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M7807 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7807 : R M7807 G := by
  exact symmetry u v required M7807 M6947 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,1],[0,1,0,0,0,1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n6947
def M7872 : List V := [(1,0,0,0,0,-4,0,6),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-6,0,8),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n7872 : R M7872 G := by
  apply branch u v required M7872 false P74
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-1,-1,1,0,0,1],[-2,-2,0,1,0,2],[1,1,0,0,1,-1],[-1,-1,0,0,0,1],[0,0,0,0,0,1]] (target:=M7850) (by rfl) n7850
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,3,0,0,0],[2,-2,3,0,0,0],[4,-4,4,1,0,0],[-3,3,-3,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M7860) (by rfl) n7860
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7869) (by rfl) n7869
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M7903 : List V := [(1,0,0,0,0,-4,0,8),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-6,0,10),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n7903 : R M7903 G := by
  apply branch u v required M7903 false P15
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[-2,0,-2,1,0,0,0],[-1,0,-1,0,1,0,0],[1,0,1,0,0,1,0],[-1,0,-1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M7898) (by rfl) n7898
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M7900) (by rfl) n7900
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M7930 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,0,0,2,-2)]
theorem n7930 : R M7930 G := by
  apply branch u v required M7930 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M7924) (by rfl) n7924
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M7929) (by rfl) n7929
def M7934 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7934 : R M7934 G := by
  exact symmetry u v required M7934 M5318 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-3],[0,0,0,0,0,-1],[0,0,0,0,1,-2]] (by rfl) n5318
def M8009 : List V := [(1,0,0,0,0,-4,0,6),(0,0,1,0,0,-6,0,8),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n8009 : R M8009 G := by
  apply branch u v required M8009 false P76
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1],[-2,-2,1,0,0,2],[-1,-1,0,1,0,1],[1,1,0,0,1,-1],[-1,-1,0,0,0,1],[0,0,0,0,0,1]] (target:=M7991) (by rfl) n7991
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8001) (by rfl) n8001
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,3,0,0],[4,-4,1,4,0,0],[2,-2,0,3,0,0],[-3,3,0,-3,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M8007) (by rfl) n8007
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,-1,0] (by decide +kernel) (by rfl)
def M8033 : List V := [(1,0,0,0,0,-4,0,8),(0,1,0,0,0,-4,0,6),(0,0,1,0,0,-6,0,10),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,4,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n8033 : R M8033 G := by
  apply branch u v required M8033 false P13
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M8028) (by rfl) n8028
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-2,0,0,1,-2,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M8030) (by rfl) n8030
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
def M8068 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n8068 : R M8068 G := by
  apply branch u v required M8068 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[-1,0,1,0,-1,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M8064) (by rfl) n8064
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M8067) (by rfl) n8067
def M8077 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n8077 : R M8077 G := by
  apply branch u v required M8077 false P27
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M8067) (by rfl) n8067
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
def M8103 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,4,0),(0,0,0,0,2,-2,0,0)]
theorem n8103 : R M8103 G := by
  apply branch u v required M8103 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0],[1,0,1,0,1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M8093) (by rfl) n8093
  · exact castRows u v required _ [[1,0,1,0,0,1],[1,-1,2,0,0,1],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M8093) (by rfl) n8093
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M8102) (by rfl) n8102
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M8146 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,-2,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-8,2)]
theorem n8146 : R M8146 G := by
  apply branch u v required M8146 false P21
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,-2],[1,-1,2,0,0,1],[-1,1,-1,1,0,-1],[-2,2,-2,0,1,-2],[-4,4,-4,0,0,-3],[-1,1,-1,0,0,-1]] (target:=M5149) (by rfl) n5149
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[-2,2,0,-1,0,-1],[-2,2,0,-2,1,-1],[-1,1,0,-1,0,0],[-3,3,0,-3,0,-1]] (target:=M8128) (by rfl) n8128
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8135) (by rfl) n8135
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8145) (by rfl) n8145
def M8202 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-4,-2)]
theorem n8202 : R M8202 G := by
  apply branch u v required M8202 false P19
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,-1],[0,0,1,0,0,0,0],[-2,0,2,1,-2,2,-1],[-2,0,2,0,-1,2,-1],[-2,0,2,0,-2,3,-1],[-1,0,1,0,-1,1,0],[-3,0,3,0,-3,3,-1]] (target:=M8201) (by rfl) n8201
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M8220 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n8220 : R M8220 G := by
  exact symmetry u v required M8220 M5203 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,1],[0,0,1,0,1],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n5203
def M8254 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,6,-6,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,6,-8,4),(0,0,0,0,2,-4,4,-2)]
theorem n8254 : R M8254 G := by
  apply branch u v required M8254 false P12
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M8145) (by rfl) n8145
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,-2],[3,0,-2,3,0,-3],[1,0,-1,2,0,-1],[3,0,-3,3,1,-3],[-2,0,2,-2,0,3],[-1,0,1,-1,0,1]] (target:=M8243) (by rfl) n8243
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M8253) (by rfl) n8253
def M8270 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,2,0,-2,2),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8270 : R M8270 G := by
  apply branch u v required M8270 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,-1],[0,0,0,1,0,0],[-1,0,-1,0,1,-1],[1,0,1,0,0,1],[0,0,0,0,0,1]] (target:=M7592) (by rfl) n7592
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8261) (by rfl) n8261
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,-1],[0,0,0,1,0,0],[1,0,-1,1,1,-1],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M8261) (by rfl) n8261
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M8269) (by rfl) n8269
def M8286 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2)]
theorem n8286 : R M8286 G := by
  apply branch u v required M8286 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[0,0,0,0,0,0,1],[-2,0,0,2,-2,1,0]] (target:=M8285) (by rfl) n8285
def M8292 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n8292 : R M8292 G := by
  exact symmetry u v required M8292 M3300 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,3,-3],[0,0,0,1,0,4,-3],[0,1,0,0,0,1,-1],[0,0,1,0,0,2,-2],[0,0,0,0,1,2,-2],[0,0,0,0,0,1,-1],[0,0,0,0,0,5,-4]] (by rfl) n3300
def M8299 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n8299 : R M8299 G := by
  exact symmetry u v required M8299 M8285 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,-1],[0,0,0,1,0,0,1],[0,1,0,0,0,0,-2],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-4],[0,0,0,0,0,0,-1],[0,0,0,0,0,1,-5]] (by rfl) n8285
def M8355 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,2,0,-2,2),(0,0,0,1,6,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n8355 : R M8355 G := by
  apply branch u v required M8355 false P33
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,-1],[0,0,0,1,0,0],[-1,-1,0,0,1,-1],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M8324) (by rfl) n8324
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8344) (by rfl) n8344
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,1],[0,0,0,1,0,0],[-1,1,0,0,0,1],[1,-1,0,0,1,-1],[0,0,0,0,0,1]] (target:=M8353) (by rfl) n8353
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M8365 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n8365 : R M8365 G := by
  apply branch u v required M8365 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,1],[1,0,-1,0,1,0],[1,0,-1,0,1,-1]] (target:=M8356) (by rfl) n8356
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M8364) (by rfl) n8364
#print axioms n7163
end Sun34.PaperC.Five
