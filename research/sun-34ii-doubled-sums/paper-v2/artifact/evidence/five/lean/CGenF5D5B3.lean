import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3911 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,4,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,4),(0,0,0,0,2,0,-2,-2),(0,0,0,0,0,2,-4,-2)]
theorem n3911 : R M3911 G := by
  apply branch u v required M3911 false P101
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-2,0,-1,0,0,0,0],[-1,0,-1,1,0,0,0],[-1,0,-1,0,1,0,0],[1,0,1,0,0,1,0],[2,0,2,0,0,0,1],[1,0,1,0,0,0,0]] (target:=M3902) (by rfl) n3902
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,-1],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,0,-1]] (target:=M3909) (by rfl) n3909
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M3937 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,2)]
theorem n3937 : R M3937 G := by
  apply branch u v required M3937 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,3,-3,0,-3,0,0],[-2,0,3,-2,0,-2,0,0],[-1,0,1,0,0,-1,0,0],[-1,0,1,-1,1,-1,0,0],[-1,0,1,-1,0,0,0,0],[0,0,0,0,0,0,1,0],[-3,0,3,-3,0,-3,0,1],[-4,0,4,-4,0,-4,0,1]] (target:=M3935) (by rfl) n3935
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M4068 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n4068 : R M4068 G := by
  apply branch u v required M4068 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4060) (by rfl) n4060
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4064) (by rfl) n4064
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[1,0,-1,1,0,1],[1,0,-1,1,0,0]] (target:=M3733) (by rfl) n3733
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4067) (by rfl) n4067
def M4077 : List V := [(1,0,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n4077 : R M4077 G := by
  exact symmetry u v required M4077 M1246 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,-1],[0,0,0,0,-1],[0,0,0,1,-1]] (by rfl) n1246
def M4140 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4140 : R M4140 G := by
  apply branch u v required M4140 false P32
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,1,0,-1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4131) (by rfl) n4131
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4133) (by rfl) n4133
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M4193 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4193 : R M4193 G := by
  exact symmetry u v required M4193 M4191 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,1,0,2,0],[0,1,0,0,1,0],[0,0,0,1,-2,0],[0,0,0,0,-1,0],[0,0,0,0,-1,1]] (by rfl) n4191
def M4217 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n4217 : R M4217 G := by
  apply branch u v required M4217 false P20
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4210) (by rfl) n4210
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M4214) (by rfl) n4214
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M4252 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,-4,0)]
theorem n4252 : R M4252 G := by
  apply branch u v required M4252 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-2,0,1,-2,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[2,0,0,2,0,1],[1,0,0,1,0,0]] (target:=M4240) (by rfl) n4240
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[2,0,-1,0,2,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[-2,0,2,0,-2,1],[-1,0,1,0,-1,0]] (target:=M4240) (by rfl) n4240
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M4251) (by rfl) n4251
def M4286 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,4,0,-4,0)]
theorem n4286 : R M4286 G := by
  apply branch u v required M4286 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[2,0,-1,0,2,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M4277) (by rfl) n4277
  · exact castRows u v required _ [[-1,1,0,1,-1,-1],[-2,0,1,2,-2,-1],[0,0,0,1,0,0],[-2,0,0,2,-1,-1],[-1,0,0,1,-1,0],[-2,0,0,2,-2,-1]] (target:=M4285) (by rfl) n4285
def M4316 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,2,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4316 : R M4316 G := by
  exact symmetry u v required M4316 M4307 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n4307
def M4328 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4328 : R M4328 G := by
  apply branch u v required M4328 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,1,0],[0,0,0,0,0,0,1]] (target:=M4327) (by rfl) n4327
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M4352 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n4352 : R M4352 G := by
  exact symmetry u v required M4352 M3733 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,1,0,-1,0],[0,1,0,0,0,0],[0,0,0,1,-2,0],[0,0,0,0,-1,0],[0,0,0,0,-2,1]] (by rfl) n3733
def M4376 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n4376 : R M4376 G := by
  apply branch u v required M4376 false P62
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,0,-3,-1],[1,0,1,1,0,0,-1,-1],[4,0,0,5,0,0,-4,-1],[0,0,0,0,1,0,0,0],[2,0,0,2,0,1,-2,-1],[5,0,0,5,0,0,-4,-1],[1,0,0,1,0,0,-1,0],[5,0,0,5,0,0,-5,-1]] (target:=M4373) (by rfl) n4373
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4387 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-8,6)]
theorem n4387 : R M4387 G := by
  apply branch u v required M4387 false P38
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,-1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[2,0,0,2,0,-2,1],[1,0,0,1,0,-1,0]] (target:=M4384) (by rfl) n4384
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4394 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n4394 : R M4394 G := by
  exact symmetry u v required M4394 M2961 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,2],[0,0,1,0,0,0],[0,0,0,1,0,1],[0,1,0,0,0,-1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n2961
def M4402 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,8,-10)]
theorem n4402 : R M4402 G := by
  apply branch u v required M4402 false P45
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0],[-2,0,1,0,-2,2,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[4,0,0,0,4,-4,1],[-1,0,0,0,-1,1,0]] (target:=M4400) (by rfl) n4400
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4413 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n4413 : R M4413 G := by
  exact symmetry u v required M4413 M4214 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,1,0,0,1],[0,1,0,0,-1,1],[0,0,0,1,-1,0],[0,0,0,0,-1,1],[0,0,0,0,-1,2]] (by rfl) n4214
def M4433 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n4433 : R M4433 G := by
  apply branch u v required M4433 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4422) (by rfl) n4422
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,0,0],[-1,1,-1,0,-1,1],[0,0,0,0,0,1]] (target:=M4427) (by rfl) n4427
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4430) (by rfl) n4430
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M4456 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n4456 : R M4456 G := by
  apply branch u v required M4456 false P50
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1],[1,1,1,0,0,-1,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,-1],[2,2,0,0,0,-1,-1],[1,1,0,0,0,-1,0],[2,2,0,0,0,-2,-1]] (target:=M4444) (by rfl) n4444
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0],[-2,2,-1,0,0,0,0],[0,0,0,1,0,0,0],[-3,3,-3,0,1,0,0],[-1,1,-1,0,0,1,0],[-4,4,-4,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M4447) (by rfl) n4447
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4453) (by rfl) n4453
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
def M4496 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,4,0),(0,0,0,0,4,-4,0,0)]
theorem n4496 : R M4496 G := by
  apply branch u v required M4496 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-2,0,-2,0,1,1],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M4473) (by rfl) n4473
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[-2,2,-2,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M4476) (by rfl) n4476
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,-1,0,-1],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-2,0,2,-2,0,-1],[-1,0,1,-1,0,-1]] (target:=M4485) (by rfl) n4485
  · exact castRows u v required _ [[1,1,-1,0,1,0],[-1,0,2,0,-1,-1],[0,0,0,1,0,0],[-2,0,2,0,-1,-1],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M4495) (by rfl) n4495
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M4516 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-4,0,0)]
theorem n4516 : R M4516 G := by
  apply branch u v required M4516 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-2,0,2,-2,0,-1],[-1,0,1,-1,0,-1]] (target:=M4485) (by rfl) n4485
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[1,0,1,-1,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[2,0,0,-2,2,-1]] (target:=M4515) (by rfl) n4515
def M4536 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4536 : R M4536 G := by
  apply branch u v required M4536 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,0,0,1,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,1,1,0],[0,0,0,0,0,0,1,0],[1,0,-1,0,1,0,1,1],[1,0,-1,0,1,0,1,0]] (target:=M4534) (by rfl) n4534
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M4604 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,-2)]
theorem n4604 : R M4604 G := by
  apply branch u v required M4604 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,0,-1],[2,-2,3,0,0,2,0,-1],[3,-3,3,1,0,3,0,-1],[1,-1,1,0,1,1,0,-1],[3,-3,3,0,0,4,0,-1],[0,0,0,0,0,0,1,0],[1,-1,1,0,0,1,0,0],[4,-4,4,0,0,4,0,-1]] (target:=M4602) (by rfl) n4602
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1,1] (by decide +kernel) (by rfl)
def M4639 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4639 : R M4639 G := by
  apply branch u v required M4639 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M4633) (by rfl) n4633
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-1,1,0,0,-1,0,0]] (target:=M4638) (by rfl) n4638
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4672 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,-2),(0,0,0,0,0,0,10,-2)]
theorem n4672 : R M4672 G := by
  apply branch u v required M4672 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,1,0,-1,0,2,-1],[-1,0,1,0,-1,0,1,0],[-1,0,1,0,-1,0,1,-1]] (target:=M4671) (by rfl) n4671
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M4675 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,2,-2),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,4,-2)]
theorem n4675 : R M4675 G := by
  exact symmetry u v required M4675 M2929 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,1,-1,0],[-1,0,0,1,-1,3,-1],[-1,0,1,0,0,1,-1],[-1,1,0,0,-1,2,-1],[0,0,0,0,-1,1,0],[0,0,0,0,1,-3,1],[0,0,0,0,0,-1,1]] (by rfl) n2929
def M4682 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4682 : R M4682 G := by
  exact symmetry u v required M4682 M4191 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,0,0],[-1,1,0,0,0,1],[-1,0,1,0,0,0],[0,0,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1]] (by rfl) n4191
def M4696 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4696 : R M4696 G := by
  apply branch u v required M4696 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[-1,0,0,0,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4692) (by rfl) n4692
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4694) (by rfl) n4694
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M4707 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-4,2),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,-2,0),(0,0,0,0,6,0,-8,2),(0,0,0,0,0,2,-2,0)]
theorem n4707 : R M4707 G := by
  apply branch u v required M4707 false P53
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,-1,-2],[1,1,1,0,0,-1,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,-1],[1,1,0,0,0,0,-1],[3,3,0,0,0,-1,-2],[3,3,0,0,0,-1,-3]] (target:=M4702) (by rfl) n4702
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,1,0] (by decide +kernel) (by rfl)
def M4711 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n4711 : R M4711 G := by
  apply branch u v required M4711 false P44
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-2,0,1,2,-2,0,0,-2],[-1,0,0,2,-1,0,0,-1],[-3,0,0,3,-2,0,0,-2],[-3,0,0,3,-3,1,0,-2],[-2,0,0,2,-2,0,1,-2],[-2,0,0,2,-2,0,0,-1],[-3,0,0,3,-3,0,0,-2]] (target:=M4710) (by rfl) n4710
def M4730 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,0,0)]
theorem n4730 : R M4730 G := by
  apply branch u v required M4730 false P42
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[0,0,0,0,0,0,1],[-1,1,0,0,-1,0,0]] (target:=M4727) (by rfl) n4727
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M4748 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n4748 : R M4748 G := by
  apply branch u v required M4748 false P46
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,0,3,0,3,-1],[2,-2,1,0,2,0,2,-1],[4,-4,0,1,4,0,4,-1],[3,-3,0,0,4,0,3,-1],[2,-2,0,0,2,1,2,-1],[4,-4,0,0,4,0,5,-1],[1,-1,0,0,1,0,1,0],[5,-5,0,0,5,0,5,-1]] (target:=M4746) (by rfl) n4746
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M4804 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n4804 : R M4804 G := by
  apply branch u v required M4804 false P28
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [47,-1,47,0,0,-47,0,-18,33] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,1,0,0],[-1,0,0,0,-1,1,0,1,0],[1,0,0,0,1,-1,0,0,0]] (target:=M4671) (by rfl) n4671
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [31,-32,31,0,0,0,0,7,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,9,0,0,9,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-33,32,0,0,-33,0,0,-19,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,2,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M4836 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,4,2)]
theorem n4836 : R M4836 G := by
  exact symmetry u v required M4836 M4834 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,3,-3,-1],[-1,0,0,1,4,-4,-2],[-1,0,1,0,2,-2,-1],[-1,1,0,0,1,-1,0],[0,0,0,0,-4,3,2],[0,0,0,0,-6,5,3],[0,0,0,0,-3,2,2]] (by rfl) n4834
def M4857 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,-2,0,0),(0,0,0,0,0,0,0,2)]
theorem n4857 : R M4857 G := by
  apply branch u v required M4857 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[-1,0,2,0,-1,-1,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-2,0,2,0,-2,-1,0],[0,0,0,0,0,0,1]] (target:=M4856) (by rfl) n4856
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M4870 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,2,0)]
theorem n4870 : R M4870 G := by
  exact symmetry u v required M4870 M4850 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,0,1,0,0,-1],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n4850
def M4877 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,0,-2,-4),(0,0,0,0,0,2,2,0)]
theorem n4877 : R M4877 G := by
  apply branch u v required M4877 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,2,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-3,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,0,-1,0,2,0,-2],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,-1],[2,0,-2,0,2,1,-2],[0,0,0,0,0,0,1],[1,0,-1,0,1,0,-1]] (target:=M4876) (by rfl) n4876
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4887 : List V := [(1,0,0,0,0,0,8,4),(0,1,0,0,0,0,6,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,2),(0,0,0,0,0,0,10,4)]
theorem n4887 : R M4887 G := by
  apply branch u v required M4887 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,2,0,0],[1,0,0,1,0,1,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,1,1,1,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,1,0,1,1,0],[2,0,-2,2,0,2,0,1],[-1,0,1,-1,0,-1,0,0]] (target:=M4671) (by rfl) n4671
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M4902 : List V := [(1,0,0,0,0,8,2,-4),(0,1,0,0,0,6,2,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,2,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,12,2,-8)]
theorem n4902 : R M4902 G := by
  apply branch u v required M4902 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0],[-1,0,1,0,-1,1,0],[-1,0,0,1,-1,1,0],[-1,0,0,0,0,1,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,1,1],[1,0,0,0,1,-1,0]] (target:=M4900) (by rfl) n4900
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-3,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,0],[2,0,-1,0,2,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,0],[2,0,-2,0,2,1,0],[4,0,-4,0,4,0,1],[1,0,-1,0,1,0,0]] (target:=M4901) (by rfl) n4901
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4919 : List V := [(1,0,0,0,0,0,4,4),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,6,4)]
theorem n4919 : R M4919 G := by
  apply branch u v required M4919 false P102
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,0,0],[2,0,-1,0,2,0,0,0],[1,0,-1,1,1,0,0,0],[2,0,-2,0,3,0,0,0],[1,0,-1,0,1,1,0,0],[0,0,0,0,0,0,1,0],[2,0,-2,0,2,0,0,1],[3,0,-3,0,3,0,0,1]] (target:=M4918) (by rfl) n4918
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,2,0] (by decide +kernel) (by rfl)
def M4938 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4938 : R M4938 G := by
  apply branch u v required M4938 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,1,-1],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,1,-1],[-1,1,-1,0,0,1,1,-1],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,1,0],[-1,1,-1,0,0,0,1,-1]] (target:=M4936) (by rfl) n4936
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,0] (by decide +kernel) (by rfl)
def M4951 : List V := [(1,0,0,0,0,6,0,-4),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n4951 : R M4951 G := by
  apply branch u v required M4951 false P40
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,4,0,-4,1,0],[1,0,1,1,0,-1,0,0],[0,0,0,1,0,0,0,0],[3,0,0,3,1,-3,1,0],[1,0,0,1,0,0,0,0],[2,0,0,2,0,-2,1,0],[5,0,0,5,0,-5,2,1],[5,0,0,5,0,-5,2,0]] (target:=M4948) (by rfl) n4948
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4983 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n4983 : R M4983 G := by
  apply branch u v required M4983 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[2,0,1,0,2,-2,0,0],[0,0,0,1,0,0,0,0],[1,0,0,0,2,-1,0,0],[2,0,0,0,2,-1,0,0],[2,0,0,0,2,-2,1,0],[3,0,0,0,3,-3,0,1],[1,0,0,0,1,-1,0,0]] (target:=M4981) (by rfl) n4981
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M4998 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n4998 : R M4998 G := by
  apply branch u v required M4998 false P27
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-7,6,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,-4,4,0,4,-3],[1,0,1,-1,1,0,1,-1],[3,0,0,-2,3,0,3,-2],[4,0,0,-4,5,0,4,-3],[1,0,0,-1,1,1,1,-1],[3,0,0,-3,3,0,4,-2],[2,0,0,-2,2,0,2,-1],[5,0,0,-5,5,0,5,-3]] (target:=M4997) (by rfl) n4997
def M5003 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-8),(0,0,1,0,0,0,0,-12),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,12)]
theorem n5003 : R M5003 G := by
  exact symmetry u v required M5003 M4901 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0,1],[0,0,0,1,0,0,1],[0,0,1,0,0,0,1],[0,1,0,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n4901
def M5030 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6)]
theorem n5030 : R M5030 G := by
  apply branch u v required M5030 false P104
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,0,0],[-1,0,0,-1,0,1,0],[-2,0,0,-2,0,0,1],[1,0,0,1,0,0,0]] (target:=M5027) (by rfl) n5027
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M5044 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6)]
theorem n5044 : R M5044 G := by
  apply branch u v required M5044 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M5042) (by rfl) n5042
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M5054 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,-2),(0,0,0,0,0,0,10,2)]
theorem n5054 : R M5054 G := by
  apply branch u v required M5054 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[-1,1,1,-1,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,0,1],[-1,1,0,-1,0,0,1,0],[1,-1,0,1,0,0,-1,1]] (target:=M5053) (by rfl) n5053
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,0,1] (by decide +kernel) (by rfl)
#print axioms n3911
end Sun34.PaperC.Five
