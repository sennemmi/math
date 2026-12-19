import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M4359 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4359 : R M4359 G := by
  exact symmetry u v required M4359 M1201 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n1201
def M4372 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n4372 : R M4372 G := by
  exact symmetry u v required M4372 M2895 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-2,2,0,0],[-1,0,1,0,-3,3,0,-1],[-1,0,0,1,-1,1,0,0],[-1,1,0,0,-4,4,0,-1],[0,0,0,0,-4,3,0,0],[0,0,0,0,-3,2,1,0],[0,0,0,0,-5,4,0,0],[0,0,0,0,-5,5,0,-1]] (by rfl) n2895
def M4383 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n4383 : R M4383 G := by
  exact symmetry u v required M4383 M853 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-4,0,0,3],[-1,1,0,0,-2,0,0,1],[-1,0,1,0,-3,0,0,2],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-2,0,0,1],[0,0,0,0,-2,1,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-5,0,0,3]] (by rfl) n853
def M4392 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n4392 : R M4392 G := by
  exact symmetry u v required M4392 M3379 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-2,0],[0,0,1,0,0,0,0],[0,0,0,1,0,1,0],[0,1,0,0,0,-1,0],[0,0,0,0,1,-2,0],[0,0,0,0,0,-4,1],[0,0,0,0,0,-1,0]] (by rfl) n3379
def M4398 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n4398 : R M4398 G := by
  exact symmetry u v required M4398 M2877 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,3,0,-2],[0,0,0,1,0,2,0,-1],[0,0,1,0,0,1,0,-1],[0,1,0,0,0,4,0,-2],[0,0,0,0,1,2,0,-1],[0,0,0,0,0,3,0,-1],[0,0,0,0,0,4,1,-2],[0,0,0,0,0,5,0,-2]] (by rfl) n2877
def M4412 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4412 : R M4412 G := by
  apply branch u v required M4412 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M4408) (by rfl) n4408
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[2,0,0,0,2,-1,0],[0,0,0,0,0,0,1]] (target:=M4411) (by rfl) n4411
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[-1,1,1,-1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[-2,2,0,-2,0,-1,0],[0,0,0,0,0,0,1]] (target:=M4411) (by rfl) n4411
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
def M4426 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n4426 : R M4426 G := by
  exact symmetry u v required M4426 M3777 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,-1,2],[0,0,0,0,1,-2,2],[0,0,0,0,0,-1,1],[0,0,0,0,0,-2,3]] (by rfl) n3777
def M4473 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n4473 : R M4473 G := by
  apply branch u v required M4473 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M3764) (by rfl) n3764
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M4472) (by rfl) n4472
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4476 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n4476 : R M4476 G := by
  apply branch u v required M4476 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,0,-1,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,1],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,1],[-1,1,0,-1,0,0,1],[-1,1,0,-1,0,-1,1],[0,0,0,0,0,0,1]] (target:=M3652) (by rfl) n3652
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,1],[-1,1,1,0,-1,-1,1],[0,0,0,1,0,0,0],[-2,2,0,0,-1,-1,2],[-1,1,0,0,-1,0,1],[-2,2,0,0,-2,-1,2],[0,0,0,0,0,0,1]] (target:=M4474) (by rfl) n4474
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
def M4486 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4486 : R M4486 G := by
  exact symmetry u v required M4486 M1201 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,1,0,0,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,0,-1],[0,0,0,0,0,1,-1]] (by rfl) n1201
def M4515 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-4)]
theorem n4515 : R M4515 G := by
  apply branch u v required M4515 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,0,1,0,1],[2,0,0,0,2,0,1]] (target:=M4506) (by rfl) n4506
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,2,0,0,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,1,0],[2,-2,2,0,0,2,-1]] (target:=M4506) (by rfl) n4506
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,1],[2,-2,0,0,2,0,1]] (target:=M4514) (by rfl) n4514
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M4531 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4531 : R M4531 G := by
  exact symmetry u v required M4531 M3908 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-2,0,0,2],[-1,1,0,0,-4,0,0,3],[-1,0,1,0,-1,0,0,1],[-1,0,0,1,-3,0,0,2],[0,0,0,0,-4,0,0,3],[0,0,0,0,-3,1,0,2],[0,0,0,0,-5,0,1,3],[0,0,0,0,-5,0,0,4]] (by rfl) n3908
def M4570 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,6,-6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,8,-12)]
theorem n4570 : R M4570 G := by
  apply branch u v required M4570 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,-1,2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,-1,1],[1,0,-1,0,1,1,0]] (target:=M4569) (by rfl) n4569
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M4577 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,4,-4),(0,0,0,0,4,0,4,-8),(0,0,0,0,0,2,4,-6)]
theorem n4577 : R M4577 G := by
  apply branch u v required M4577 false P9
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,3,0,0,-1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,-2,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,0,0,1,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0],[1,0,0,0,1,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,0],[1,0,-1,0,1,1,0],[0,0,0,0,0,0,1],[2,0,-2,0,2,1,0]] (target:=M4576) (by rfl) n4576
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M4600 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n4600 : R M4600 G := by
  exact symmetry u v required M4600 M1000 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-4,0,3,0],[-1,0,0,1,-2,0,1,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-4,1,2,0],[0,0,0,0,-5,0,3,0]] (by rfl) n1000
def M4628 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4628 : R M4628 G := by
  apply branch u v required M4628 false P34
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,1],[1,1,0,0,0,0,1],[1,1,0,0,0,-1,2],[1,1,0,0,0,-1,1]] (target:=M4619) (by rfl) n4619
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M4627) (by rfl) n4627
def M4636 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n4636 : R M4636 G := by
  exact symmetry u v required M4636 M3867 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,0,0],[-1,0,0,1,-4,4,0,-1],[-1,0,1,0,-1,1,0,0],[-1,1,0,0,-2,2,0,0],[0,0,0,0,-3,2,0,0],[0,0,0,0,-4,3,0,0],[0,0,0,0,-5,4,1,-1],[0,0,0,0,-5,5,0,-1]] (by rfl) n3867
def M4644 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2)]
theorem n4644 : R M4644 G := by
  apply branch u v required M4644 false P52
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1,0,0],[0,0,1,0,0,0,0,0],[1,-1,0,2,0,1,0,0],[1,-1,0,1,1,1,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,-1,0,1,0,1,0,0]] (target:=M4643) (by rfl) n4643
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M4665 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,2,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0)]
theorem n4665 : R M4665 G := by
  apply branch u v required M4665 false P52
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,1,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,-1,0,1],[0,0,0,1,0,0,0],[-1,1,0,-1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,1,0,-1]] (target:=M4659) (by rfl) n4659
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4663) (by rfl) n4663
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M4692 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4692 : R M4692 G := by
  apply branch u v required M4692 false P30
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,-1,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,0,1,0],[1,1,0,0,0,-1,2,0],[1,1,0,0,0,-1,1,1],[1,1,0,0,0,-1,1,0]] (target:=M4690) (by rfl) n4690
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,0,-3] (by decide +kernel) (by rfl)
def M4700 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n4700 : R M4700 G := by
  exact symmetry u v required M4700 M2938 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,0,1],[-1,0,0,1,-4,4,0,1],[-1,0,1,0,-1,1,0,0],[-1,1,0,0,-2,2,0,0],[0,0,0,0,-3,2,0,1],[0,0,0,0,-2,1,0,1],[0,0,0,0,-5,4,1,1],[0,0,0,0,-5,5,0,1]] (by rfl) n2938
def M4726 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n4726 : R M4726 G := by
  exact symmetry u v required M4726 M210 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,0],[-1,1,0,0,-3,0,2,0],[-1,0,0,1,-4,0,3,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,1,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-5,0,4,0]] (by rfl) n210
def M4741 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n4741 : R M4741 G := by
  apply branch u v required M4741 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,-1,0],[-2,2,-2,0,0,-1,1],[-1,1,-1,0,0,-1,1],[-2,2,-2,0,0,-2,1]] (target:=M4739) (by rfl) n4739
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,2] (by decide +kernel) (by rfl)
def M4745 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n4745 : R M4745 G := by
  exact symmetry u v required M4745 M1426 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,2,-1],[0,0,0,1,0,0,4,-2],[0,1,0,0,0,0,3,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1426
def M4766 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0)]
theorem n4766 : R M4766 G := by
  apply branch u v required M4766 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,1],[-1,1,-1,0,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4761) (by rfl) n4761
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4765) (by rfl) n4765
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M4782 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0)]
theorem n4782 : R M4782 G := by
  apply branch u v required M4782 false P48
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,1,0],[0,0,0,1,0,0,0],[-1,0,-1,0,1,1,-1],[-1,0,-1,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4772) (by rfl) n4772
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[-1,1,-1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4781) (by rfl) n4781
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,1],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4772) (by rfl) n4772
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-1] (by decide +kernel) (by rfl)
def M4799 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2)]
theorem n4799 : R M4799 G := by
  apply branch u v required M4799 false P30
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[0,0,1,0,0,0,0,0],[-1,-1,0,1,0,1,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,-1,0,0,0,1,-1,0]] (target:=M4643) (by rfl) n4643
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2] (by decide +kernel) (by rfl)
def M4830 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,-2,2,0),(0,0,0,0,0,0,0,4)]
theorem n4830 : R M4830 G := by
  apply branch u v required M4830 false P113
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[-1,1,1,0,-1,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M4823) (by rfl) n4823
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[1,0,0,-1,1,-1,0],[0,0,0,0,0,0,1]] (target:=M4829) (by rfl) n4829
def M4833 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n4833 : R M4833 G := by
  exact symmetry u v required M4833 M1451 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-3,0,3,1],[-1,1,0,0,-4,0,4,1],[-1,0,0,1,-2,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,2,1],[0,0,0,0,-3,1,2,1],[0,0,0,0,-2,0,1,1],[0,0,0,0,-5,0,5,1]] (by rfl) n1451
def M4844 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,4,0,-4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,6,0,-4),(0,0,0,0,0,0,2,2)]
theorem n4844 : R M4844 G := by
  apply branch u v required M4844 false P22
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,-1,1],[-1,0,2,-1,0,-1,-1,1],[-3,0,3,-2,0,-3,-1,3],[-2,0,2,-2,1,-2,-1,2],[-2,0,2,-2,0,-1,-1,2],[-1,0,1,-1,0,-1,0,1],[0,0,0,0,0,0,0,1],[-3,0,3,-3,0,-3,-1,3]] (target:=M4643) (by rfl) n4643
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M4855 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n4855 : R M4855 G := by
  exact symmetry u v required M4855 M987 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-3,0,2,0],[-1,1,0,0,-4,0,3,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-3,1,2,0],[0,0,0,0,-5,0,4,0]] (by rfl) n987
def M4934 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4934 : R M4934 G := by
  exact symmetry u v required M4934 M4643 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,2,0,-1],[0,0,0,1,0,1,0,-1],[0,0,1,0,0,4,0,-1],[0,1,0,0,0,3,0,-1],[0,0,0,0,1,3,0,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,5,0,-1]] (by rfl) n4643
def M4947 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4947 : R M4947 G := by
  exact symmetry u v required M4947 M4643 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-2,2,0,0],[-1,0,0,1,-1,1,0,0],[-1,0,1,0,-4,4,0,-1],[-1,1,0,0,-3,3,0,-1],[0,0,0,0,-4,3,0,-1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-2,1,1,-1],[0,0,0,0,-5,5,0,-2]] (by rfl) n4643
def M4976 : List V := [(1,0,0,0,0,6,-4,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,8,-8,0)]
theorem n4976 : R M4976 G := by
  apply branch u v required M4976 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,-2,2,0,0,1,1],[3,-3,3,0,0,0,2],[2,-2,2,0,0,0,1]] (target:=M3104) (by rfl) n3104
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,0,-2,1,-1],[-1,0,1,0,-1,0,0],[-2,0,2,0,-2,0,-1]] (target:=M4975) (by rfl) n4975
  · exact castRows u v required _ [[-1,1,0,1,-1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,0,2,-2,3,-1],[-3,0,0,3,-3,3,-1],[-2,0,0,2,-2,2,-1]] (target:=M3104) (by rfl) n3104
def M5009 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n5009 : R M5009 G := by
  exact symmetry u v required M5009 M4264 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,0],[0,-1,0,0,0,1],[0,0,1,0,0,1],[0,0,0,1,-1,0],[0,0,0,0,-1,1],[0,0,0,0,-1,2]] (by rfl) n4264
def M5014 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,8,-2)]
theorem n5014 : R M5014 G := by
  apply branch u v required M5014 false P15
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0,-1],[0,0,1,0,0,0,0,0],[-3,3,0,-2,0,0,0,-1],[-2,2,0,-2,1,0,0,-1],[-3,3,0,-3,0,1,0,-1],[-2,2,0,-2,0,0,1,-1],[-1,1,0,-1,0,0,0,0],[-4,4,0,-4,0,0,0,-1]] (target:=M4643) (by rfl) n4643
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,2,0,-1] (by decide +kernel) (by rfl)
def M5026 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n5026 : R M5026 G := by
  exact symmetry u v required M5026 M987 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,1],[-1,1,0,0,-3,0,3,1],[-1,0,0,1,-4,0,4,1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-4,1,3,1],[0,0,0,0,-3,0,2,1],[0,0,0,0,-5,0,5,1]] (by rfl) n987
def M5069 : List V := [(1,0,0,0,0,-2,2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n5069 : R M5069 G := by
  apply branch u v required M5069 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M3009) (by rfl) n3009
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,-1,1,1,0],[0,0,0,0,0,0,1]] (target:=M3009) (by rfl) n3009
def M5073 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n5073 : R M5073 G := by
  apply branch u v required M5073 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3009) (by rfl) n3009
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M5072) (by rfl) n5072
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3009) (by rfl) n3009
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,1] (by decide +kernel) (by rfl)
def M5097 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,6,-6)]
theorem n5097 : R M5097 G := by
  apply branch u v required M5097 false P8
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M5095) (by rfl) n5095
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
def M5100 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n5100 : R M5100 G := by
  apply branch u v required M5100 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [7,8,0,-1,0,-4,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,-1],[2,-2,2,0,0,1,-1],[0,0,0,0,0,0,1]] (target:=M3104) (by rfl) n3104
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M5099) (by rfl) n5099
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,-1],[-2,0,0,2,-2,1,-1],[0,0,0,0,0,0,1]] (target:=M3104) (by rfl) n3104
def M5129 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n5129 : R M5129 G := by
  apply branch u v required M5129 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[1,0,0,0,1,-1,0,1],[1,0,0,0,1,-1,0,0]] (target:=M5128) (by rfl) n5128
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,0,-2] (by decide +kernel) (by rfl)
def M5149 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n5149 : R M5149 G := by
  apply branch u v required M5149 false P84
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[2,0,2,0,0,1,-2],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M5139) (by rfl) n5139
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M5147) (by rfl) n5147
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M5156 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,18),(0,0,0,0,0,0,0,20)]
theorem n5156 : R M5156 G := by
  apply branch u v required M5156 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,1,-2],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,-1,0,1,-2],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,0,0,1,0,-1,0,2,-2],[-1,0,0,-1,0,1,0,-1,2]] (target:=M5155) (by rfl) n5155
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,1,0],[-1,1,-1,0,0,0,-1,0,0]] (target:=M5155) (by rfl) n5155
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,27,0,0,0,27,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,-1,8,-8,0,0,8,-12] (by decide +kernel) (by rfl)
def M5181 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,-2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n5181 : R M5181 G := by
  apply branch u v required M5181 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,-2,1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,-1,1,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M5178) (by rfl) n5178
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-5,1,4,-5,2,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M5196 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,-2)]
theorem n5196 : R M5196 G := by
  apply branch u v required M5196 false P50
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,-1,1,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,-1,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,-1,0,-1,1,1],[-1,0,0,-1,0,-1,1,0]] (target:=M5155) (by rfl) n5155
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
def M5227 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n5227 : R M5227 G := by
  exact symmetry u v required M5227 M1702 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-2,0,1,0],[-1,1,0,0,-1,0,1,0],[-1,0,1,0,-4,0,2,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-5,0,2,0]] (by rfl) n1702
def M5249 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n5249 : R M5249 G := by
  exact symmetry u v required M5249 M2513 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-4,0,4,0],[-1,1,0,0,-1,0,1,0],[-1,0,0,1,-2,0,2,0],[-1,0,1,0,-3,0,3,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,1,1,0],[0,0,0,0,-3,0,2,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n2513
#print axioms n4359
end Sun34.PaperC.Five
