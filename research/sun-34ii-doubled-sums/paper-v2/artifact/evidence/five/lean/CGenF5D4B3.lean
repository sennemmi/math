import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3239 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,-2)]
theorem n3239 : R M3239 G := by
  apply branch u v required M3239 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1,-1],[-1,1,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,1,0],[-1,1,-1,0,0,0,1,-1]] (target:=M3238) (by rfl) n3238
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M3258 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n3258 : R M3258 G := by
  apply branch u v required M3258 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,-1,1,0,0,1,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M3253) (by rfl) n3253
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-1,1],[2,0,2,0,0,-1,0]] (target:=M3254) (by rfl) n3254
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,-1],[-1,1,0,-1,0,0,-1],[-2,2,0,-2,0,-1,-1],[-2,2,0,-2,0,-1,-2]] (target:=M3254) (by rfl) n3254
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,1],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,-1],[-1,0,1,-1,0,1,-1],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,0,-1]] (target:=M3256) (by rfl) n3256
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,-1] (by decide +kernel) (by rfl)
def M3262 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-4,0)]
theorem n3262 : R M3262 G := by
  exact symmetry u v required M3262 M3010 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3010
def M3277 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,2,-6,0),(0,0,0,0,0,4,-4,0)]
theorem n3277 : R M3277 G := by
  apply branch u v required M3277 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[2,2,1,0,0,-1,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,1],[4,4,0,0,0,-2,1]] (target:=M3267) (by rfl) n3267
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,0,3,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,1,-1],[-1,1,-1,0,1,-1,1],[-3,3,-3,0,0,-2,3],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M3274) (by rfl) n3274
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[-2,2,1,-2,0,-1,-1],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,0],[-3,3,0,-3,0,-1,-1],[-2,2,0,-2,0,-1,0],[-4,4,0,-4,0,-2,-1]] (target:=M3275) (by rfl) n3275
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,0,-1],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-3,3,0,0,-3,1,1],[-1,1,0,0,-1,0,1],[-2,2,0,0,-2,0,1]] (target:=M3276) (by rfl) n3276
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,1,-1,7,-7,3,6] (by decide +kernel) (by rfl)
def M3279 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,-4,0)]
theorem n3279 : R M3279 G := by
  exact symmetry u v required M3279 M849 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n849
def M3281 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,2,-4,-2),(0,0,0,0,0,4,-4,0)]
theorem n3281 : R M3281 G := by
  apply branch u v required M3281 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,1],[1,-1,1,0,1,1,-1],[2,-2,2,0,0,3,-2],[2,-2,2,0,0,2,-1],[1,-1,1,0,0,1,-1]] (target:=M3274) (by rfl) n3274
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[1,-1,0,0,2,0,-1],[1,-1,0,0,1,1,-1],[1,-1,0,0,1,0,0],[2,-2,0,0,2,0,-1]] (target:=M3256) (by rfl) n3256
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M3298 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n3298 : R M3298 G := by
  apply branch u v required M3298 false P28
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [39,-1,39,0,0,-39,0,-15,27] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,1,0,-1,1,0,0],[0,0,0,1,0,0,0,0,0],[1,0,0,1,1,-1,1,0,0],[1,0,0,1,0,0,1,0,0],[0,0,0,0,0,0,1,0,0],[1,0,0,1,0,-1,1,1,0],[-1,0,0,-1,0,1,-1,0,0]] (target:=M3297) (by rfl) n3297
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [51,-52,0,0,51,0,0,21,-36] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,0,1] (by decide +kernel) (by rfl)
def M3326 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-8),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4)]
theorem n3326 : R M3326 G := by
  apply branch u v required M3326 false P18
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1,1,0],[1,0,0,1,0,-1,1,0],[1,0,-1,2,0,-1,1,0],[1,0,-1,1,1,-1,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,1,0,-1,1,0]] (target:=M3325) (by rfl) n3325
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
def M3345 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-6)]
theorem n3345 : R M3345 G := by
  apply branch u v required M3345 false P57
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1,0],[-2,0,-1,0,0,0,2,0],[0,0,0,1,0,0,0,0],[-3,0,-3,0,1,0,3,0],[-2,0,-2,0,0,1,2,0],[-1,0,-1,0,0,0,2,0],[-3,0,-3,0,0,0,3,1],[-1,0,-1,0,0,0,1,0]] (target:=M3342) (by rfl) n3342
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M3361 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n3361 : R M3361 G := by
  apply branch u v required M3361 false P74
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,-1,0,-1,0,0],[0,0,0,1,0,0,0,0],[-1,1,0,-1,1,-1,0,0],[-1,1,0,-1,0,0,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,-1,0,1],[1,-1,0,1,0,1,0,0]] (target:=M3297) (by rfl) n3297
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M3374 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,-4,0)]
theorem n3374 : R M3374 G := by
  apply branch u v required M3374 false P60
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,0,-1],[2,2,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M3365) (by rfl) n3365
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[1,0,1,0,0,1,-1],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M3372) (by rfl) n3372
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,0],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,-1,1],[-1,1,0,-1,0,-1,0]] (target:=M3125) (by rfl) n3125
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,-1,0,-1,-1],[0,0,0,1,0,0,0],[-1,0,1,-1,1,-1,-1],[-2,0,2,-2,0,-1,-1],[-1,0,1,-1,0,-1,0],[-2,0,2,-2,0,-2,-1]] (target:=M3365) (by rfl) n3365
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,1] (by decide +kernel) (by rfl)
def M3381 : List V := [(1,0,0,0,0,6,-4,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,8,-8,0)]
theorem n3381 : R M3381 G := by
  apply branch u v required M3381 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,1,1,0,0],[2,0,0,2,0,1,0],[4,0,0,4,0,0,1],[1,0,0,1,0,0,0]] (target:=M3379) (by rfl) n3379
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,0,-1],[2,-2,0,2,0,1,1],[3,-3,0,3,0,0,2],[2,-2,0,2,0,0,1]] (target:=M3104) (by rfl) n3104
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[2,0,-2,2,1,0,0],[1,0,-1,1,0,1,0],[3,0,-3,3,0,0,1],[4,0,-4,4,0,0,1]] (target:=M3380) (by rfl) n3380
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[1,0,1,-1,1,1,-1],[0,0,0,1,0,0,0],[-2,0,0,2,-1,-2,1],[-3,0,0,3,-3,-2,2],[-1,0,0,1,-1,-1,1],[-4,0,0,4,-4,-4,3]] (target:=M3112) (by rfl) n3112
def M3382 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,4,-8,4)]
theorem n3382 : R M3382 G := by
  apply branch u v required M3382 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-2,0,2,0,-2,-2,1],[-1,0,1,0,-1,-1,0]] (target:=M3125) (by rfl) n3125
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,1,-1],[0,0,0,1,0,0,0],[-1,0,0,1,0,-1,0],[-2,0,0,2,-2,-1,1],[-1,0,0,1,-1,-1,1],[-2,0,0,2,-2,-2,1]] (target:=M3112) (by rfl) n3112
def M3383 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n3383 : R M3383 G := by
  apply branch u v required M3383 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,1],[1,-1,0,1,0,1,1],[0,0,0,0,0,0,1],[2,-2,0,2,0,1,2]] (target:=M3112) (by rfl) n3112
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,0]] (target:=M3256) (by rfl) n3256
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3394 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-4,-2)]
theorem n3394 : R M3394 G := by
  apply branch u v required M3394 false P94
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,1,-1],[1,0,1,0,1,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,2,-1],[1,0,0,0,1,1,0],[2,0,0,0,2,2,-1]] (target:=M3390) (by rfl) n3390
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,1,-1] (by decide +kernel) (by rfl)
def M3411 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n3411 : R M3411 G := by
  apply branch u v required M3411 false P43
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,1,0],[1,0,0,0,1,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,0,1,0,1,1],[-1,0,1,0,-1,0,-1,0]] (target:=M3410) (by rfl) n3410
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,1,-1] (by decide +kernel) (by rfl)
def M3438 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,0,-2)]
theorem n3438 : R M3438 G := by
  apply branch u v required M3438 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,1],[0,0,0,0,0,0,1],[-2,2,-2,0,0,-1,2]] (target:=M3431) (by rfl) n3431
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,0],[0,0,0,0,0,0,1],[1,0,-1,0,1,0,0]] (target:=M3437) (by rfl) n3437
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1],[2,0,0,-2,2,-1,0]] (target:=M3431) (by rfl) n3431
def M3498 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n3498 : R M3498 G := by
  apply branch u v required M3498 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,-1],[3,0,4,0,0,-3,0,-1],[4,0,4,1,0,-4,0,-1],[0,0,0,0,1,0,0,0],[4,0,4,0,0,-3,0,-1],[4,0,4,0,0,-4,1,-1],[1,0,1,0,0,-1,0,0],[5,0,5,0,0,-5,0,-1]] (target:=M3494) (by rfl) n3494
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,0,4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,0,4,-2] (by decide +kernel) (by rfl)
def M3526 : List V := [(1,0,0,0,0,0,2,-4),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-2)]
theorem n3526 : R M3526 G := by
  apply branch u v required M3526 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1,0,-1],[1,-1,1,0,1,1,0,-1],[1,-1,0,1,1,1,0,-1],[2,-2,0,0,3,2,0,-1],[1,-1,0,0,1,2,0,-1],[1,-1,0,0,1,1,1,-1],[1,-1,0,0,1,1,0,0],[2,-2,0,0,2,2,0,-1]] (target:=M3525) (by rfl) n3525
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M3538 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,-6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,0,2)]
theorem n3538 : R M3538 G := by
  apply branch u v required M3538 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,-1,0,-1,0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,0,0,1],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,-1,0,1],[0,0,0,0,0,0,0,1]] (target:=M3536) (by rfl) n3536
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M3547 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,-6,0),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,2)]
theorem n3547 : R M3547 G := by
  apply branch u v required M3547 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,0,0,0],[-1,0,1,-1,0,-1,1,0],[-1,0,1,-1,0,-1,0,0],[0,0,0,0,0,0,0,1]] (target:=M3536) (by rfl) n3536
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3594 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,2,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,-6,0),(0,0,0,0,0,4,2,0),(0,0,0,0,0,0,0,2)]
theorem n3594 : R M3594 G := by
  apply branch u v required M3594 false P61
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,6,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,-6,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,6,-6,0,0,-3,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,2,0,-1,-1,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-2,0,2,0,-2,-1,-1,0],[-1,0,1,0,-1,-1,0,0],[-2,0,2,0,-2,-2,-1,0],[0,0,0,0,0,0,0,1]] (target:=M3536) (by rfl) n3536
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,-1,0,1] (by decide +kernel) (by rfl)
def M3606 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n3606 : R M3606 G := by
  exact symmetry u v required M3606 M1093 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,4,-1],[0,0,0,1,0,0,2,-1],[0,1,0,0,0,0,3,-1],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,5,-1]] (by rfl) n1093
def M3645 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3645 : R M3645 G := by
  apply branch u v required M3645 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3634) (by rfl) n3634
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3634) (by rfl) n3634
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3644) (by rfl) n3644
def M3659 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3659 : R M3659 G := by
  apply branch u v required M3659 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,-1],[-1,1,0,-1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3658) (by rfl) n3658
def M3695 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n3695 : R M3695 G := by
  exact symmetry u v required M3695 M632 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,-1,0,2,0],[-1,1,0,-1,0,1,0],[-1,0,1,0,0,0,0],[0,0,0,-1,0,1,0],[0,0,0,-1,1,1,0],[0,0,0,-1,0,1,1],[0,0,0,-2,0,3,0]] (by rfl) n632
def M3733 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3733 : R M3733 G := by
  apply branch u v required M3733 false P50
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,-1,0],[1,1,1,0,-1,-1,0],[0,0,0,1,0,0,0],[1,1,0,0,0,-1,0],[2,2,0,0,-1,-1,0],[2,2,0,0,-1,-2,1],[2,2,0,0,-1,-2,0]] (target:=M3716) (by rfl) n3716
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[-2,2,-2,0,1,0,0],[-1,1,-1,0,0,1,0],[-2,2,-2,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M3720) (by rfl) n3720
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3729) (by rfl) n3729
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
def M3778 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,4,2,-6,0),(0,0,0,0,0,4,-4,0)]
theorem n3778 : R M3778 G := by
  apply branch u v required M3778 false P20
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[2,2,0,0,1,-1,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,1],[4,4,0,0,0,-2,1]] (target:=M3769) (by rfl) n3769
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,0,1,0,0],[-3,3,-3,0,0,1,0],[-2,2,-2,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M3634) (by rfl) n3634
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,1,-1],[-3,3,0,-3,0,-2,1],[-1,1,0,-1,0,-1,1],[-2,2,0,-2,0,-2,1]] (target:=M3771) (by rfl) n3771
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,1],[1,-1,1,0,1,0,-1],[0,0,0,1,0,0,0],[-2,2,0,0,-1,-1,1],[-3,3,0,0,-3,-1,2],[-2,2,0,0,-2,-1,2],[-4,4,0,0,-4,-2,3]] (target:=M3777) (by rfl) n3777
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,1,1] (by decide +kernel) (by rfl)
def M3781 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,4,2,-4,-2),(0,0,0,0,0,4,-4,0)]
theorem n3781 : R M3781 G := by
  apply branch u v required M3781 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,2,0,0,0,-1],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[1,-1,1,0,0,1,-1],[1,-1,1,0,0,0,0],[2,-2,2,0,0,0,-1]] (target:=M3780) (by rfl) n3780
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,1,-1],[-1,1,0,1,-1,-1,1],[0,0,0,0,1,0,0],[2,-2,0,0,2,3,-2],[2,-2,0,0,2,2,-1],[1,-1,0,0,1,1,-1]] (target:=M3634) (by rfl) n3634
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,-1] (by decide +kernel) (by rfl)
def M3782 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,-4,0)]
theorem n3782 : R M3782 G := by
  exact symmetry u v required M3782 M1202 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n1202
def M3786 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3786 : R M3786 G := by
  exact symmetry u v required M3786 M3278 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,1,0],[0,1,0,0,-1,0],[0,0,0,0,-2,1],[0,0,0,0,-1,0]] (by rfl) n3278
def M3839 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,0,0)]
theorem n3839 : R M3839 G := by
  apply branch u v required M3839 false P30
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,0,-1],[0,0,0,1,0,0],[1,1,0,0,1,-1],[0,0,0,0,0,1],[-1,-1,0,0,0,1]] (target:=M3809) (by rfl) n3809
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M3818) (by rfl) n3818
  · exact castRows u v required _ [[1,0,0,1,0,0],[-1,1,1,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,1],[2,-2,0,2,0,1]] (target:=M3834) (by rfl) n3834
  · exact castRows u v required _ [[1,0,0,0,1,0],[1,-1,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M3838) (by rfl) n3838
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M3848 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,-8)]
theorem n3848 : R M3848 G := by
  apply branch u v required M3848 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,-2,2,0],[2,0,-1,0,2,-2,2,0],[0,0,0,1,0,0,0,0],[3,0,-3,0,4,-3,3,0],[2,0,-2,0,2,-1,2,0],[0,0,0,0,0,0,1,0],[4,0,-4,0,4,-4,4,1],[1,0,-1,0,1,-1,1,0]] (target:=M3847) (by rfl) n3847
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M3870 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0)]
theorem n3870 : R M3870 G := by
  apply branch u v required M3870 false P69
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,6,0,0,6,-6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,-3,0,0,4,0,0,1],[2,-2,1,0,2,0,0,0],[3,-3,0,1,3,0,0,1],[3,-3,0,0,4,0,0,1],[1,-1,0,0,1,1,0,0],[4,-4,0,0,4,0,1,1],[2,-2,0,0,2,0,0,1],[5,-5,0,0,5,0,0,2]] (target:=M3868) (by rfl) n3868
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M3902 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-8),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,6)]
theorem n3902 : R M3902 G := by
  apply branch u v required M3902 false P20
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,1],[1,-1,1,0,1,0,0,1],[1,-1,0,1,1,0,0,1],[1,-1,0,0,2,0,0,1],[0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,1,-1],[0,0,0,0,0,0,0,1],[1,-1,0,0,1,0,0,1]] (target:=M3901) (by rfl) n3901
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M3935 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n3935 : R M3935 G := by
  exact symmetry u v required M3935 M1446 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-3,0,3,-1],[-1,1,0,0,-2,0,2,-1],[-1,0,0,1,-4,0,4,-2],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,2,-1],[0,0,0,0,-3,1,2,-1],[0,0,0,0,-5,0,4,-2],[0,0,0,0,-5,0,5,-3]] (by rfl) n1446
def M3939 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n3939 : R M3939 G := by
  apply branch u v required M3939 false P20
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,0],[1,-1,0,0,1,0,1,0],[1,-1,0,0,1,0,0,1],[1,-1,0,0,1,0,0,0]] (target:=M3938) (by rfl) n3938
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
def M3980 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,4,4,-4,-4)]
theorem n3980 : R M3980 G := by
  apply branch u v required M3980 false P23
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[1,-1,1,0,1,0],[-2,2,-2,0,0,1],[1,-1,1,0,0,0]] (target:=M3963) (by rfl) n3963
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[-1,0,2,-1,0,-1],[0,0,0,1,0,0],[-2,0,2,-2,1,-1],[1,0,-1,1,0,1],[-2,0,2,-2,0,-1]] (target:=M3971) (by rfl) n3971
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,1],[-1,0,1,1,-1,-1],[-1,0,1,0,0,-1],[2,0,-2,0,2,3],[1,0,-1,0,1,1]] (target:=M3979) (by rfl) n3979
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,-1] (by decide +kernel) (by rfl)
def M4032 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n4032 : R M4032 G := by
  apply branch u v required M4032 false P41
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4002) (by rfl) n4002
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4020) (by rfl) n4020
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4031) (by rfl) n4031
def M4060 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n4060 : R M4060 G := by
  apply branch u v required M4060 false P28
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[-1,-1,0,0,1,1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M4055) (by rfl) n4055
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[2,0,0,0,2,-1,1],[2,0,0,0,2,-1,0]] (target:=M4059) (by rfl) n4059
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,-1],[-1,1,1,-1,0,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,-1],[-2,2,0,-2,0,-1,-1],[-2,2,0,-2,0,-1,-2]] (target:=M4059) (by rfl) n4059
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,-1],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,1],[1,0,0,-1,1,1,-1],[1,0,0,-1,1,0,0],[1,0,0,-1,1,0,-1]] (target:=M3780) (by rfl) n3780
def M4064 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n4064 : R M4064 G := by
  apply branch u v required M4064 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,-1],[1,-1,1,1,0,0,-1],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,1],[1,-1,0,1,0,1,-1],[2,-2,0,2,0,1,-1],[2,-2,0,2,0,1,-2]] (target:=M4063) (by rfl) n4063
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,0],[1,0,0,0,1,-1,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[1,0,-1,0,1,0,0],[2,0,-2,0,2,-1,1],[2,0,-2,0,2,-1,0]] (target:=M4063) (by rfl) n4063
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4074 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,4,-2),(0,0,0,0,4,0,-4,0)]
theorem n4074 : R M4074 G := by
  apply branch u v required M4074 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[3,0,-3,3,1,1],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M4073) (by rfl) n4073
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M4133 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4133 : R M4133 G := by
  exact symmetry u v required M4133 M4131 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0,0],[0,0,1,0,1,0,-1],[0,1,0,0,1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,1,1,-1],[0,0,0,0,2,0,-1]] (by rfl) n4131
def M4191 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4191 : R M4191 G := by
  apply branch u v required M4191 false P50
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,0,-1,0],[2,2,0,0,-1,-1,0],[2,2,0,0,-1,-2,1],[2,2,0,0,-1,-2,0]] (target:=M4179) (by rfl) n4179
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-1,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4188) (by rfl) n4188
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M4195 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4195 : R M4195 G := by
  exact symmetry u v required M4195 M4047 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,1,0,1],[0,1,0,0,1],[0,0,0,1,-2],[0,0,0,0,-1]] (by rfl) n4047
def M4214 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n4214 : R M4214 G := by
  apply branch u v required M4214 false P7
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,2,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4213) (by rfl) n4213
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4239 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,-4,0)]
theorem n4239 : R M4239 G := by
  apply branch u v required M4239 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1],[1,0,0,0,1,-1],[0,0,0,1,0,0],[1,0,-1,0,2,-1],[-1,0,1,0,-1,1],[-2,0,2,0,-2,1]] (target:=M4073) (by rfl) n4073
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-2,0,0,2,-2,1]] (target:=M4238) (by rfl) n4238
def M4251 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,2,-4)]
theorem n4251 : R M4251 G := by
  apply branch u v required M4251 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M4249) (by rfl) n4249
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,-1,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,0,1],[-2,0,2,-2,0,-1,0]] (target:=M4250) (by rfl) n4250
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
#print axioms n3239
end Sun34.PaperC.Five
