import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5131 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n5131 : R M5131 G := by
  apply branch u v required M5131 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,-1,0,1,0,1,0],[-1,-1,0,0,1,1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M5122) (by rfl) n5122
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[0,0,1,0,0,0,0],[-2,2,0,-1,0,-1,0],[-3,3,0,-3,1,-2,0],[1,-1,0,1,0,1,0],[2,-2,0,2,0,1,0],[0,0,0,0,0,0,1]] (target:=M5129) (by rfl) n5129
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M5160 : List V := [(1,0,0,0,0,6,0,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n5160 : R M5160 G := by
  apply branch u v required M5160 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,4,0,0,-4,1,0],[0,0,1,0,0,0,0,0],[3,0,3,1,0,-3,1,0],[1,0,1,0,1,-1,0,0],[1,0,1,0,0,0,0,0],[2,0,2,0,0,-2,1,0],[5,0,5,0,0,-5,2,1],[5,0,5,0,0,-5,2,0]] (target:=M5156) (by rfl) n5156
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,-5,-1,6,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,-3,0] (by decide +kernel) (by rfl)
def M5193 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n5193 : R M5193 G := by
  exact symmetry u v required M5193 M5149 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,-1],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,-2],[0,0,0,0,1,-3],[0,0,0,0,0,-1]] (by rfl) n5149
def M5200 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n5200 : R M5200 G := by
  apply branch u v required M5200 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[0,0,1,0,0,0,0],[-2,0,-2,1,0,1,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[2,0,2,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M5196) (by rfl) n5196
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M5228 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n5228 : R M5228 G := by
  apply branch u v required M5228 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,-5,-1,0,0,6,0,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-1,33,0,0,-33,33,-19,10] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,1,0],[1,0,0,1,0,-1,0,0,0]] (target:=M5227) (by rfl) n5227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [47,-1,0,0,47,-47,0,-18,33] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,1,0],[-1,1,-1,0,0,0,-1,0,0]] (target:=M5227) (by rfl) n5227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-33,32,0,-33,0,0,0,-19,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [31,-32,0,0,31,0,0,7,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,6,0,0,-6,3,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,0,-3,7] (by decide +kernel) (by rfl)
def M5250 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-2),(0,0,0,1,0,0,12,-2),(0,0,0,0,2,0,8,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,14,-2)]
theorem n5250 : R M5250 G := by
  apply branch u v required M5250 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[5,1,-5,0,5,0,0,-4],[4,0,-3,0,4,0,0,-3],[2,0,-2,1,2,0,0,-2],[3,0,-3,0,4,0,0,-3],[2,0,-2,0,2,1,0,-2],[1,0,-1,0,1,0,1,-1],[3,0,-3,0,3,0,0,-2],[7,0,-7,0,7,0,0,-5]] (target:=M5249) (by rfl) n5249
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M5263 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,12,-2),(0,0,0,1,0,0,16,-2),(0,0,0,0,2,0,12,-2),(0,0,0,0,0,2,8,-2),(0,0,0,0,0,0,18,-2)]
theorem n5263 : R M5263 G := by
  apply branch u v required M5263 false P69
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,0,3,0,0,-2],[7,-7,1,0,7,0,0,-4],[6,-6,0,1,6,0,0,-4],[2,-2,0,0,3,0,0,-2],[6,-6,0,0,6,1,0,-4],[1,-1,0,0,1,0,1,-1],[2,-2,0,0,2,0,0,-1],[9,-9,0,0,9,0,0,-5]] (target:=M5262) (by rfl) n5262
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M5290 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n5290 : R M5290 G := by
  apply branch u v required M5290 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,-1],[-1,0,0,-1,1,1,0,0,-1],[-1,0,0,-1,0,2,0,0,-1],[-1,0,0,-1,0,1,1,0,-1],[-1,0,0,-1,0,1,0,1,-1],[1,0,0,1,0,-1,0,0,1]] (target:=M5289) (by rfl) n5289
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-39,38,-39,0,0,0,-39,-15,27] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[-1,1,0,0,-1,0,1,0,0],[-1,1,0,0,-1,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M5289) (by rfl) n5289
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,-4,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
def M5316 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n5316 : R M5316 G := by
  exact symmetry u v required M5316 M132 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,-1,0,2,0],[-1,1,0,0,0,0,0],[-1,0,1,-1,0,1,0],[0,0,0,-1,0,1,0],[0,0,0,-1,1,1,0],[0,0,0,-1,0,1,1],[0,0,0,-2,0,3,0]] (by rfl) n132
def M5328 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,6,-6)]
theorem n5328 : R M5328 G := by
  exact symmetry u v required M5328 M5149 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,0,1],[0,0,0,0,1,0]] (by rfl) n5149
def M5338 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-6)]
theorem n5338 : R M5338 G := by
  apply branch u v required M5338 false P39
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,0,0,0,0],[1,0,0,1,0,-1,1,0],[1,0,0,1,0,-1,0,1],[1,0,0,1,0,-1,0,0]] (target:=M5336) (by rfl) n5336
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M5352 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n5352 : R M5352 G := by
  exact symmetry u v required M5352 M202 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,-1,0,2,0],[-1,1,0,0,0,0,0],[-1,0,1,-1,0,1,0],[0,0,0,-1,0,1,0],[0,0,0,-1,1,1,0],[0,0,0,-1,0,1,1],[0,0,0,-2,0,3,0]] (by rfl) n202
def M5366 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,2),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n5366 : R M5366 G := by
  apply branch u v required M5366 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,1,-1,1,0,0,-1],[-1,0,0,0,0,1,0,0,-1],[-1,0,0,0,-1,2,0,0,-1],[-1,0,0,0,-1,1,1,0,-1],[-1,0,0,0,-1,1,0,1,-1],[1,0,0,0,1,-1,0,0,1]] (target:=M5365) (by rfl) n5365
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-39,38,-39,0,0,0,-39,-15,27] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,-1,1,0,0,0,0],[-1,1,0,-1,0,1,0,0,0],[-1,1,0,-1,0,0,1,0,0],[-1,1,0,-1,0,0,0,1,0],[1,-1,0,1,0,0,0,0,0]] (target:=M5365) (by rfl) n5365
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,-4,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,0,1] (by decide +kernel) (by rfl)
def M5384 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,8,-2),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n5384 : R M5384 G := by
  apply branch u v required M5384 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,-1,1],[-1,0,0,-1,1,0,-1,1],[-1,0,0,-1,0,1,-1,1],[-1,0,0,-1,0,0,0,1],[-1,0,0,-1,0,0,-1,2],[-1,0,0,-1,0,0,-1,1]] (target:=M5382) (by rfl) n5382
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
def M5385 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,-2),(0,0,0,0,4,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n5385 : R M5385 G := by
  apply branch u v required M5385 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,3,0,-3,1,0,-2],[-2,0,3,0,-2,1,0,-2],[-1,0,1,1,-1,0,0,-1],[-2,0,2,0,-1,1,0,-2],[-1,0,1,0,-1,1,0,-1],[0,0,0,0,0,0,1,0],[-2,0,2,0,-2,1,0,-1],[-4,0,4,0,-4,2,0,-3]] (target:=M5249) (by rfl) n5249
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
def M5401 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,-2)]
theorem n5401 : R M5401 G := by
  apply branch u v required M5401 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,1,0,0,0,0,1,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,1,0],[-1,1,0,0,-1,0,1,-1]] (target:=M5400) (by rfl) n5400
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M5425 : List V := [(1,0,0,0,0,0,12,-6),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,14,-8)]
theorem n5425 : R M5425 G := by
  apply branch u v required M5425 false P19
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[5,-4,5,0,0,5,0,2],[2,-2,3,0,0,2,0,1],[1,-1,1,1,0,1,0,0],[4,-4,4,0,1,4,0,2],[2,-2,2,0,0,3,0,1],[6,-6,6,0,0,6,1,3],[5,-5,5,0,0,5,0,3],[7,-7,7,0,0,7,0,4]] (target:=M5424) (by rfl) n5424
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,3,0] (by decide +kernel) (by rfl)
def M5450 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-2)]
theorem n5450 : R M5450 G := by
  apply branch u v required M5450 false P14
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,0,-1,0,0,0],[-1,1,0,1,-1,0,0,0],[-2,2,0,0,-1,0,0,1],[-2,2,0,0,-2,1,0,1],[-1,1,0,0,-1,0,1,0],[-1,1,0,0,-1,0,0,1],[-2,2,0,0,-2,0,0,1]] (target:=M5449) (by rfl) n5449
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,-1] (by decide +kernel) (by rfl)
def M5453 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n5453 : R M5453 G := by
  exact symmetry u v required M5453 M1750 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,3,-2],[0,0,0,1,0,0,2,-2],[0,1,0,0,0,0,1,-1],[0,0,1,0,0,0,4,-3],[0,0,0,0,1,0,2,-2],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,5,-3]] (by rfl) n1750
def M5471 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,2,2),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,2)]
theorem n5471 : R M5471 G := by
  apply branch u v required M5471 false P71
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,1,-3,-2],[2,0,1,2,0,1,-2,-2],[2,0,0,3,0,1,-2,-2],[1,0,0,1,1,0,-1,-1],[1,0,0,1,0,1,-1,-1],[4,0,0,4,0,2,-3,-3],[2,0,0,2,0,1,-2,-1],[4,0,0,4,0,2,-4,-3]] (target:=M5470) (by rfl) n5470
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M5473 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,2),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,2)]
theorem n5473 : R M5473 G := by
  apply branch u v required M5473 false P71
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1,0],[0,0,1,0,0,0,0,0],[-1,0,-1,1,0,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,1,0,0,0,0,0],[-1,0,-1,0,0,0,1,1],[1,0,1,0,0,0,-1,0]] (target:=M5365) (by rfl) n5365
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,-1] (by decide +kernel) (by rfl)
def M5491 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,10,-2),(0,0,0,1,0,0,8,-2),(0,0,0,0,2,0,8,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,12,-2)]
theorem n5491 : R M5491 G := by
  apply branch u v required M5491 false P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[-5,0,-5,1,0,0,0,0],[-4,0,-4,0,1,0,0,0],[-4,0,-4,0,0,1,0,0],[-3,0,-3,0,0,0,1,0],[-5,0,-5,0,0,0,0,1],[-6,0,-6,0,0,0,0,1]] (target:=M5489) (by rfl) n5489
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M5498 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,6,-4)]
theorem n5498 : R M5498 G := by
  apply branch u v required M5498 false P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[-2,2,1,-2,0,0,2,-1],[-1,1,0,0,0,0,1,-1],[-2,2,0,-2,1,0,2,-1],[-2,2,0,-2,0,1,2,-1],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1,0],[-3,3,0,-3,0,0,3,-1]] (target:=M5497) (by rfl) n5497
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1,0,0] (by decide +kernel) (by rfl)
def M5510 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n5510 : R M5510 G := by
  apply branch u v required M5510 false P19
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,1,-1,0,-1,1],[-1,0,0,0,0,0,-1,1],[-1,0,0,0,-1,1,-1,1],[-1,0,0,0,-1,0,0,1],[-1,0,0,0,-1,0,-1,2],[-1,0,0,0,-1,0,-1,1]] (target:=M5508) (by rfl) n5508
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,1,0] (by decide +kernel) (by rfl)
def M5512 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,2,-2),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n5512 : R M5512 G := by
  apply branch u v required M5512 false P19
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,3,-3,0,1,0,-2],[-2,0,3,-2,0,1,0,-2],[-2,0,2,-1,0,1,0,-2],[-1,0,1,-1,1,0,0,-1],[-1,0,1,-1,0,1,0,-1],[0,0,0,0,0,0,1,0],[-2,0,2,-2,0,1,0,-1],[-4,0,4,-4,0,2,0,-3]] (target:=M5511) (by rfl) n5511
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
def M5535 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n5535 : R M5535 G := by
  apply branch u v required M5535 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,27,0,0,-27,27,0,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,-1,0,1,1,0,0],[0,0,0,0,0,0,0,1,0],[1,0,0,1,0,-1,0,0,0]] (target:=M5534) (by rfl) n5534
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,0,0,-27,27,0,-27,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,-9,0,0,0,-9,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,27,0,0,0,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,0,0],[1,-1,0,1,1,0,0,1,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,-1,0,0,1,0,1,1,0],[0,0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,0,-1,0]] (target:=M5534) (by rfl) n5534
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,5,0,-6,0,6,-6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,0,0,3,0] (by decide +kernel) (by rfl)
def M5577 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n5577 : R M5577 G := by
  apply branch u v required M5577 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,-1],[1,-1,2,0,0,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,1,0,0,1,0,-1],[1,-1,1,0,0,0,1,-1],[2,-2,2,0,0,0,1,-1],[2,-2,2,0,0,0,1,-2]] (target:=M5575) (by rfl) n5575
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M5590 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n5590 : R M5590 G := by
  exact symmetry u v required M5590 M1052 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-2,0,0,2],[-1,1,0,0,-3,0,0,2],[-1,0,1,0,-4,0,0,3],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,1,0,3],[0,0,0,0,-5,0,1,3],[0,0,0,0,-5,0,0,4]] (by rfl) n1052
def M5606 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-12),(0,0,0,0,0,0,2,-6)]
theorem n5606 : R M5606 G := by
  apply branch u v required M5606 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,0,0,0,0,0,-1],[-1,0,-1,1,0,0,0,-1],[0,0,0,0,1,0,0,0],[-1,0,-1,0,0,1,0,-1],[-2,0,-2,0,0,0,1,-2],[-1,0,-1,0,0,0,0,0],[-1,0,-1,0,0,0,0,-1]] (target:=M5336) (by rfl) n5336
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,2,0,0] (by decide +kernel) (by rfl)
def M5618 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-6),(0,0,0,0,0,0,2,0)]
theorem n5618 : R M5618 G := by
  apply branch u v required M5618 false P9
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,-1,0],[1,0,1,-1,1,1,-1,0],[2,0,0,-1,2,2,-1,0],[0,0,0,0,1,0,0,0],[1,0,0,-1,1,2,-1,0],[1,0,0,-1,1,1,0,0],[0,0,0,0,0,0,0,1],[2,0,0,-2,2,2,-1,0]] (target:=M5617) (by rfl) n5617
def M5632 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,12),(0,0,0,0,0,0,2,0)]
theorem n5632 : R M5632 G := by
  apply branch u v required M5632 false P55
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-3,0,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,0,0,1,0,0,1],[0,0,0,0,0,0,0,1],[-1,0,0,0,-1,0,1,-1]] (target:=M5617) (by rfl) n5617
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M5641 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n5641 : R M5641 G := by
  exact symmetry u v required M5641 M1446 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-2,0,0,1],[-1,1,0,0,-4,0,0,2],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-5,1,0,1],[0,0,0,0,-5,0,0,2]] (by rfl) n1446
def M5656 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0)]
theorem n5656 : R M5656 G := by
  apply branch u v required M5656 false P9
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,1,0,0],[1,0,1,-1,1,0,0,0],[2,0,0,-1,2,1,0,0],[0,0,0,0,1,0,0,0],[1,0,0,-1,1,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[3,0,0,-3,3,2,0,0]] (target:=M5617) (by rfl) n5617
def M5663 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,4)]
theorem n5663 : R M5663 G := by
  apply branch u v required M5663 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,-1,0,0,0,1,-1],[0,0,0,0,0,0,0,1],[1,0,1,0,0,0,0,1]] (target:=M5511) (by rfl) n5511
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
def M5678 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-2)]
theorem n5678 : R M5678 G := by
  apply branch u v required M5678 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1,1],[1,0,0,0,1,0,-1,1],[2,0,-2,1,2,0,-2,3],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,1,-1,1],[1,0,-1,0,1,0,0,1],[1,0,-1,0,1,0,-1,2],[2,0,-2,0,2,0,-2,3]] (target:=M5677) (by rfl) n5677
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M5680 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n5680 : R M5680 G := by
  exact symmetry u v required M5680 M1316 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n1316
def M5708 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-10),(0,0,0,0,0,0,8,-10)]
theorem n5708 : R M5708 G := by
  apply branch u v required M5708 false P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1,0],[3,0,-2,0,3,3,-3,2],[2,0,-2,1,2,2,-2,1],[0,0,0,0,1,0,0,0],[3,0,-3,0,3,4,-3,2],[1,0,-1,0,1,1,0,0],[1,0,-1,0,1,1,-1,1],[4,0,-4,0,4,4,-4,3]] (target:=M5707) (by rfl) n5707
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
def M5709 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,2,0,-8),(0,0,1,0,0,2,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-10),(0,0,0,0,0,4,0,-14),(0,0,0,0,0,0,2,-4)]
theorem n5709 : R M5709 G := by
  apply branch u v required M5709 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,-1,0],[-1,0,1,0,-1,0,-1,0],[-1,0,0,1,-1,0,-1,0],[0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,-1,0],[-3,0,0,0,-3,0,-1,0],[-2,0,0,0,-2,0,-1,1],[-2,0,0,0,-2,0,-1,0]] (target:=M5470) (by rfl) n5470
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,-3,2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,3,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M5725 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n5725 : R M5725 G := by
  apply branch u v required M5725 false P82
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,1,0,-1,0,-1,1],[-1,0,0,1,-1,0,-1,1],[0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,-1,1],[-2,0,0,0,-2,0,-1,2],[-1,0,0,0,-1,0,-1,2],[-1,0,0,0,-1,0,-1,1]] (target:=M5575) (by rfl) n5575
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M5749 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n5749 : R M5749 G := by
  exact symmetry u v required M5749 M1446 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-3,0,0,2],[-1,1,0,0,-2,0,0,1],[-1,0,1,0,-4,0,0,2],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,1,0,1],[0,0,0,0,-5,0,1,1],[0,0,0,0,-5,0,0,2]] (by rfl) n1446
def M5785 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n5785 : R M5785 G := by
  exact symmetry u v required M5785 M1093 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n1093
def M5790 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,-2)]
theorem n5790 : R M5790 G := by
  apply branch u v required M5790 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,-1],[1,-1,2,0,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,1,0,0,1,1,-1],[1,-1,1,0,0,0,2,-1],[1,-1,1,0,0,0,1,0],[2,-2,2,0,0,0,2,-1]] (target:=M5789) (by rfl) n5789
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,1,-2,2,0,-2] (by decide +kernel) (by rfl)
def M5798 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,-6)]
theorem n5798 : R M5798 G := by
  apply branch u v required M5798 false P102
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,-1],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,1,1],[-1,0,1,0,-1,0,0,0],[-1,0,1,0,-1,0,0,-1]] (target:=M5511) (by rfl) n5511
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M5806 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-14),(0,0,0,0,0,0,2,-14)]
theorem n5806 : R M5806 G := by
  apply branch u v required M5806 false P55
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,-1,0],[1,1,0,1,0,1,-1,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,2,-1,0],[1,1,0,0,0,1,0,0],[1,1,0,0,0,1,-1,1],[1,1,0,0,0,1,-1,0]] (target:=M5804) (by rfl) n5804
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,2,0,-1,0,0,-1],[-1,0,1,1,-1,0,0,-1],[0,0,0,0,1,0,0,0],[-1,0,1,0,-1,1,0,-1],[-2,0,2,0,-2,0,1,-2],[-2,0,2,0,-2,0,0,-1],[-1,0,1,0,-1,0,0,-1]] (target:=M5805) (by rfl) n5805
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2] (by decide +kernel) (by rfl)
def M5819 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n5819 : R M5819 G := by
  exact symmetry u v required M5819 M1052 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0,0,2],[-1,0,1,0,-3,0,0,2],[-1,1,0,0,-4,0,0,3],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-4,0,0,3],[0,0,0,0,-4,0,1,3],[0,0,0,0,-5,1,0,3],[0,0,0,0,-5,0,0,4]] (by rfl) n1052
def M5834 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,2)]
theorem n5834 : R M5834 G := by
  apply branch u v required M5834 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,0,-2,0],[2,-2,1,2,0,0,-2,0],[3,-3,0,4,0,0,-3,0],[0,0,0,0,1,0,0,0],[2,-2,0,2,0,1,-2,0],[2,-2,0,2,0,0,-1,0],[3,-3,0,3,0,0,-3,1],[4,-4,0,4,0,0,-4,1]] (target:=M5833) (by rfl) n5833
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,-1] (by decide +kernel) (by rfl)
def M5848 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,2),(0,0,0,0,0,0,8,2)]
theorem n5848 : R M5848 G := by
  apply branch u v required M5848 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,3,0,0,-3,3,-3],[1,0,2,0,0,-1,1,-1],[2,0,2,1,0,-2,2,-2],[0,0,0,0,1,0,0,0],[1,0,1,0,0,0,1,-1],[3,0,3,0,0,-3,4,-3],[3,0,3,0,0,-3,3,-2],[4,0,4,0,0,-4,4,-3]] (target:=M5847) (by rfl) n5847
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M5849 : List V := [(1,0,0,0,0,2,0,4),(0,1,0,0,0,2,0,8),(0,0,1,0,0,2,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,6),(0,0,0,0,0,4,0,10),(0,0,0,0,0,0,2,2)]
theorem n5849 : R M5849 G := by
  apply branch u v required M5849 false P59
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,-1,1,0],[-1,-1,1,0,0,-1,1,0],[-1,-1,0,1,0,-1,1,0],[0,0,0,0,1,0,0,0],[-1,-1,0,0,0,0,1,0],[1,1,0,0,0,1,-1,0],[0,0,0,0,0,0,0,1],[-2,-2,0,0,0,-2,3,0]] (target:=M5262) (by rfl) n5262
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
#print axioms n5131
end Sun34.PaperC.Five
