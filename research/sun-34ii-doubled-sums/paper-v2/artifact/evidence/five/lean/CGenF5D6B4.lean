import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M6149 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,-4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n6149 : R M6149 G := by
  apply branch u v required M6149 false P17
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,-2,1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M6148) (by rfl) n6148
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M6170 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,-6,0,8),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,2,0,-4)]
theorem n6170 : R M6170 G := by
  apply branch u v required M6170 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M6156) (by rfl) n6156
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-3,0,1,-3,0,0],[-1,0,0,0,0,0],[-2,0,0,-2,1,0],[1,0,0,1,0,1],[-1,0,0,-1,0,0]] (target:=M6163) (by rfl) n6163
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[2,0,-1,2,0,0],[1,0,-1,2,0,0],[1,0,-1,1,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M6167) (by rfl) n6167
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
def M6224 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-4,-2),(0,0,0,0,2,0,-4,-2),(0,0,0,0,0,2,-10,-4)]
theorem n6224 : R M6224 G := by
  apply branch u v required M6224 false P89
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,2,0],[-1,0,2,-1,0,-1,0],[0,0,0,1,0,0,0],[-2,0,2,-2,1,-2,0],[-2,0,2,-2,0,-1,0],[-5,0,5,-5,0,-5,1],[-1,0,1,-1,0,-1,0]] (target:=M6223) (by rfl) n6223
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M6225 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,4,-2,0,-4),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n6225 : R M6225 G := by
  exact symmetry u v required M6225 M5731 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,-2],[0,0,1,0,0,1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n5731
def M6234 : List V := [(1,0,0,0,0,2,0,4),(0,1,0,0,0,2,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,2,6),(0,0,0,0,2,2,2,6),(0,0,0,0,0,4,2,10),(0,0,0,0,0,0,4,0)]
theorem n6234 : R M6234 G := by
  apply branch u v required M6234 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,4,0,-4,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-5,0,0,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,1,1],[-3,3,1,0,-3,0,1,1],[0,0,0,1,0,0,0,0],[-1,1,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0],[-1,1,0,0,-1,0,1,0],[-2,2,0,0,-2,0,1,1],[-4,4,0,0,-4,0,2,1]] (target:=M6232) (by rfl) n6232
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M6251 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,2,8)]
theorem n6251 : R M6251 G := by
  apply branch u v required M6251 false P56
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,0,1],[1,0,-1,0,1,0,0]] (target:=M6249) (by rfl) n6249
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M6263 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,6),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,8)]
theorem n6263 : R M6263 G := by
  apply branch u v required M6263 false P11
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,0],[-1,0,1,-1,0,1,0],[-2,0,2,-2,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M6249) (by rfl) n6249
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-1,0,1,0,-1,-1,1],[-1,0,1,0,-1,-1,0]] (target:=M6262) (by rfl) n6262
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M6287 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,2,-4,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-6,0),(0,0,0,0,2,2,-6,-2),(0,0,0,0,0,4,-8,-2)]
theorem n6287 : R M6287 G := by
  apply branch u v required M6287 false P14
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1],[-1,1,0,0,0,0,-1],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,-1],[-1,1,-1,0,0,1,-1],[-1,1,-1,0,0,0,0],[-2,2,-2,0,0,0,-1]] (target:=M6282) (by rfl) n6282
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0],[-2,2,1,0,-2,0,0],[0,0,0,1,0,0,0],[-3,3,0,0,-2,0,0],[-3,3,0,0,-3,1,0],[-4,4,0,0,-4,0,1],[-1,1,0,0,-1,0,0]] (target:=M6285) (by rfl) n6285
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M6319 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,8,-6,-2)]
theorem n6319 : R M6319 G := by
  apply branch u v required M6319 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,-2,0],[-3,3,1,-3,0,-3,0],[-1,1,0,0,0,-1,0],[-1,1,0,-1,1,-1,0],[-2,2,0,-2,0,-1,0],[-3,3,0,-3,0,-3,1],[-4,4,0,-4,0,-4,1]] (target:=M4983) (by rfl) n4983
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
def M6368 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,6,-2,-2,0),(0,0,0,1,8,-2,-2,-2),(0,0,0,0,10,-2,-2,-2)]
theorem n6368 : R M6368 G := by
  apply branch u v required M6368 false P57
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,0,0],[1,1,0,1,0,0],[1,1,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M6353) (by rfl) n6353
  · exact castRows u v required _ [[2,1,2,0,0,-1],[4,0,5,0,0,-2],[1,0,1,1,0,-1],[3,0,3,0,1,-2],[3,0,3,0,0,-1],[5,0,5,0,0,-2]] (target:=M6361) (by rfl) n6361
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M6387 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,4,4,-6),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,4,2,-6),(0,0,0,0,0,6,4,-8)]
theorem n6387 : R M6387 G := by
  apply branch u v required M6387 false P11
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,0,-1],[-1,0,0,0,0,0,0],[1,0,1,1,0,0,-1],[0,0,0,0,1,0,0],[1,0,1,0,0,1,-1],[1,0,1,0,0,0,0],[3,0,3,0,0,0,-1]] (target:=M6378) (by rfl) n6378
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,0],[-1,0,2,-1,0,0,0],[-2,0,2,-1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,-2,0,1,0],[-2,0,2,-2,0,0,1],[-3,0,3,-3,0,0,1]] (target:=M6385) (by rfl) n6385
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M6418 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,4,2,-4)]
theorem n6418 : R M6418 G := by
  apply branch u v required M6418 false P17
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[1,0,1,1,0,0,-1],[1,0,1,0,1,0,-1],[0,0,0,0,0,1,0],[-1,0,-1,0,0,0,1],[2,0,2,0,0,0,-1]] (target:=M6411) (by rfl) n6411
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,-1],[0,0,0,0,1,0,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1],[2,-2,2,0,0,1,-1]] (target:=M6414) (by rfl) n6414
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1],[1,-1,0,1,0,0,0]] (target:=M6416) (by rfl) n6416
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,-1,0],[1,-1,0,1,1,1,-1],[1,-1,0,0,2,1,-1],[0,0,0,0,0,1,0],[-1,1,0,0,-1,-1,1],[2,-2,0,0,2,2,-1]] (target:=M6411) (by rfl) n6411
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
def M6425 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,4,-2,-2)]
theorem n6425 : R M6425 G := by
  apply branch u v required M6425 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0],[1,0,0,0,1,0,-1],[-1,0,0,1,0,0,0],[-2,0,0,2,-2,1,1],[-1,0,0,1,-1,0,1],[-2,0,0,2,-2,0,1]] (target:=M5986) (by rfl) n5986
def M6456 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n6456 : R M6456 G := by
  apply branch u v required M6456 false P48
  apply ten
  · exact castRows u v required _ [[4,5,0,0,0,0,-4,-2],[3,3,1,0,0,0,-3,-2],[0,0,0,1,0,0,0,0],[1,1,0,0,1,0,-1,-1],[1,1,0,0,0,1,-1,-1],[5,5,0,0,0,0,-4,-2],[3,3,0,0,0,0,-3,-1],[5,5,0,0,0,0,-5,-2]] (target:=M6451) (by rfl) n6451
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,4,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,2] (by decide +kernel) (by rfl)
def M6470 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,-4,0,2)]
theorem n6470 : R M6470 G := by
  apply branch u v required M6470 false P15
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,2],[3,0,-2,0,3,3],[1,0,-1,1,1,1],[3,0,-3,0,4,3],[-2,0,2,0,-2,-1],[-1,0,1,0,-1,-1]] (target:=M6469) (by rfl) n6469
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M6483 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,6,-2,-4)]
theorem n6483 : R M6483 G := by
  apply branch u v required M6483 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,0,-1],[-1,1,0,0,0,0,0],[-2,2,0,-2,1,0,0],[-3,3,0,-3,0,1,1],[-2,2,0,-2,0,0,1],[-3,3,0,-3,0,0,1]] (target:=M6482) (by rfl) n6482
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,0,0] (by decide +kernel) (by rfl)
def M6510 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n6510 : R M6510 G := by
  apply branch u v required M6510 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[2,0,0,-2,2,-1]] (target:=M6509) (by rfl) n6509
def M6513 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8)]
theorem n6513 : R M6513 G := by
  apply branch u v required M6513 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,0],[-1,1,0,-1,0,1]] (target:=M5285) (by rfl) n5285
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5800) (by rfl) n5800
def M6529 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n6529 : R M6529 G := by
  apply branch u v required M6529 false P19
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M6521) (by rfl) n6521
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[0,0,1,0,0,0],[-1,1,0,1,-1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M6528) (by rfl) n6528
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M6541 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-6,0),(0,0,1,0,0,0,-4,0),(0,0,0,1,0,0,-8,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n6541 : R M6541 G := by
  apply branch u v required M6541 false P96
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,0,1],[-1,0,0,0,-1,0,0]] (target:=M6538) (by rfl) n6538
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M6553 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-6,0),(0,0,1,0,0,0,-8,0),(0,0,0,1,0,0,-8,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n6553 : R M6553 G := by
  apply branch u v required M6553 false P54
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,2,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,1,0],[-1,1,1,-1,0,1,0],[-1,1,0,0,0,1,0],[-1,1,0,-1,1,1,0],[0,0,0,0,0,1,0],[-1,1,0,-1,0,1,1],[-1,1,0,-1,0,1,0]] (target:=M6552) (by rfl) n6552
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6566 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n6566 : R M6566 G := by
  exact symmetry u v required M6566 M2382 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,0,1],[-1,1,0,0,0,3],[-1,0,1,0,0,2],[0,0,0,-1,0,3],[0,0,0,-1,1,3],[0,0,0,-1,0,4]] (by rfl) n2382
def M6635 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n6635 : R M6635 G := by
  apply branch u v required M6635 false P96
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,0,0],[-3,0,1,0,-3,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,0,-1,0,0],[2,0,0,0,2,1,0],[1,0,0,0,1,0,1],[1,0,0,0,1,0,0]] (target:=M6633) (by rfl) n6633
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M6659 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-4,0,0)]
theorem n6659 : R M6659 G := by
  apply branch u v required M6659 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[2,0,2,0,0,1],[1,0,1,0,0,0]] (target:=M6649) (by rfl) n6649
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[1,0,-1,0,2,0],[-2,0,2,0,-2,1],[-1,0,1,0,-1,0]] (target:=M6658) (by rfl) n6658
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[1,0,0,0,1,0],[1,0,0,-1,2,0],[-2,0,0,2,-2,1],[-1,0,0,1,-1,0]] (target:=M6649) (by rfl) n6649
def M6667 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n6667 : R M6667 G := by
  exact symmetry u v required M6667 M5106 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,-1],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,-1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n5106
def M6693 : List V := [(1,0,0,0,0,0,14,-12),(0,1,0,0,0,0,18,-16),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,16,-14),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,10,-12),(0,0,0,0,0,0,20,-20)]
theorem n6693 : R M6693 G := by
  apply branch u v required M6693 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,0,6,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,-5,5,0,0,0,-6,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1,0],[1,-1,1,0,1,0,-1,0],[0,0,0,1,0,0,0,0],[1,-1,0,0,2,0,-1,0],[0,0,0,0,0,1,0,0],[1,-1,0,0,1,0,0,0],[-1,1,0,0,-1,0,1,0]] (target:=M6692) (by rfl) n6692
  · exact castRows u v required _ [[1,1,-1,1,0,1,0,0],[1,0,0,1,0,1,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,1,1,1,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,1,0,1,1,0],[-1,0,1,-1,0,-1,0,0]] (target:=M6692) (by rfl) n6692
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,-1,6,-6,6,0,2] (by decide +kernel) (by rfl)
def M6697 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,6,-2,-4)]
theorem n6697 : R M6697 G := by
  apply branch u v required M6697 false P13
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-2,0,1,0,-2,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,0,-1,0,0],[0,0,0,0,0,1,0],[-2,0,0,0,-2,0,1],[-3,0,0,0,-3,0,1]] (target:=M6686) (by rfl) n6686
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M6698 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,2,-6,0),(0,0,0,0,0,4,-4,0)]
theorem n6698 : R M6698 G := by
  exact symmetry u v required M6698 M5997 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5997
def M6714 : List V := [(1,0,0,0,0,8,-4,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-4,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,10,-6,0)]
theorem n6714 : R M6714 G := by
  apply branch u v required M6714 false P46
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,-2],[-1,1,1,0,-1,0,-1],[-4,4,0,1,-4,0,-3],[-1,1,0,0,0,0,-1],[-3,3,0,0,-3,1,-2],[-2,2,0,0,-2,0,-1],[-5,5,0,0,-5,0,-3]] (target:=M6712) (by rfl) n6712
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6738 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,8,0,0),(0,0,0,1,0,6,0,2),(0,0,0,0,2,6,0,0),(0,0,0,0,0,10,0,0),(0,0,0,0,0,0,2,0)]
theorem n6738 : R M6738 G := by
  exact symmetry u v required M6738 M6009 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n6009
def M6750 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,6,2),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,0)]
theorem n6750 : R M6750 G := by
  exact symmetry u v required M6750 M6009 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (by rfl) n6009
def M6769 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n6769 : R M6769 G := by
  apply branch u v required M6769 false P34
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,-1],[1,-1,0,1,0,1,-1],[2,-2,0,2,0,0,-1],[1,-1,0,1,0,0,-1]] (target:=M6764) (by rfl) n6764
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M6768) (by rfl) n6768
def M6793 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,0,-2)]
theorem n6793 : R M6793 G := by
  apply branch u v required M6793 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[0,0,0,0,0,0,1],[1,0,0,1,0,-1,0]] (target:=M6789) (by rfl) n6789
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6796 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,4,-6,2)]
theorem n6796 : R M6796 G := by
  apply branch u v required M6796 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,2,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,-1],[-1,0,1,0,0,-1,0],[1,0,-1,1,1,1,-1],[2,0,-2,2,0,3,-1],[1,0,-1,1,0,1,0],[2,0,-2,2,0,2,-1]] (target:=M6795) (by rfl) n6795
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,1,-2,2,0] (by decide +kernel) (by rfl)
def M6818 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n6818 : R M6818 G := by
  exact symmetry u v required M6818 M5935 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,4,-2],[0,0,0,1,0,0,0],[0,1,0,0,0,2,-1],[0,0,1,0,0,1,-1],[0,0,0,0,1,1,-1],[0,0,0,0,0,2,-1],[0,0,0,0,0,5,-2]] (by rfl) n5935
def M6846 : List V := [(1,0,0,0,0,6,-4,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,-2,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,8,-6,2)]
theorem n6846 : R M6846 G := by
  apply branch u v required M6846 false P48
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,0,-2],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[1,1,0,0,1,0,-1],[1,1,0,0,0,1,-1],[3,3,0,0,0,0,-2],[1,1,0,0,0,0,-1]] (target:=M6840) (by rfl) n6840
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,0,3,0,-3],[1,0,1,0,1,0,-1],[1,0,0,1,1,0,-1],[2,0,0,0,3,0,-2],[1,0,0,0,1,1,-1],[3,0,0,0,3,0,-2],[4,0,0,0,4,0,-3]] (target:=M6842) (by rfl) n6842
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M6862 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,8,-10),(0,0,0,0,0,0,10,-10)]
theorem n6862 : R M6862 G := by
  apply branch u v required M6862 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,0],[1,0,2,0,0,-1,0,0],[0,0,0,1,0,0,0,0],[2,0,2,0,1,-2,0,0],[2,0,2,0,0,-1,0,0],[3,0,3,0,0,-3,1,0],[3,0,3,0,0,-3,0,1],[1,0,1,0,0,-1,0,0]] (target:=M6858) (by rfl) n6858
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M6907 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n6907 : R M6907 G := by
  apply branch u v required M6907 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M6888) (by rfl) n6888
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,1],[1,0,1,0,0,1],[0,0,0,0,0,1]] (target:=M6903) (by rfl) n6903
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M6923 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,-1,2,0,0,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n6923 : R M6923 G := by
  apply branch u v required M6923 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,0,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6921) (by rfl) n6921
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M6957 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,8,0,-2,-4),(0,0,0,1,6,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n6957 : R M6957 G := by
  apply branch u v required M6957 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6947) (by rfl) n6947
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[-1,0,0,2,-1,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M6956) (by rfl) n6956
def M6970 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,6,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-2,0),(0,0,0,0,0,8,-2,0)]
theorem n6970 : R M6970 G := by
  apply branch u v required M6970 false P72
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,-1],[1,1,1,0,0,0,-1],[1,1,0,1,0,0,-1],[2,2,0,0,1,0,-1],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M6967) (by rfl) n6967
  · exact castRows u v required _ [[2,1,2,0,0,2,-3],[1,0,2,0,0,1,-2],[1,0,1,1,0,1,-2],[3,0,3,0,1,3,-4],[2,0,2,0,0,3,-3],[1,0,1,0,0,1,-1],[4,0,4,0,0,4,-5]] (target:=M4998) (by rfl) n4998
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,-1],[-1,1,1,0,-1,0,-1],[-1,1,0,1,-1,0,-1],[-3,3,0,0,-2,0,-1],[-2,2,0,0,-2,1,-1],[-1,1,0,0,-1,0,0],[-4,4,0,0,-4,0,-1]] (target:=M4998) (by rfl) n4998
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
def M6986 : List V := [(1,0,0,0,0,10,-4,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,12,-6,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-2,0),(0,0,0,0,0,14,-6,0)]
theorem n6986 : R M6986 G := by
  apply branch u v required M6986 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,2,0],[-1,0,0,0,0,1,0],[-3,0,-3,1,0,3,0],[-1,0,-1,0,1,1,0],[-1,0,-1,0,0,2,0],[-3,0,-3,0,0,3,1],[-1,0,-1,0,0,1,0]] (target:=M6984) (by rfl) n6984
  · exact castRows u v required _ [[-4,1,0,-4,0,4,1],[-3,0,1,-3,0,3,1],[-2,0,0,-1,0,2,0],[-5,0,0,-5,1,5,2],[-3,0,0,-3,0,4,1],[-2,0,0,-2,0,2,1],[-7,0,0,-7,0,7,3]] (target:=M4998) (by rfl) n4998
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,-2],[-4,4,-3,0,0,0,-2],[-5,5,-5,1,0,0,-3],[-2,2,-2,0,1,0,-1],[-4,4,-4,0,0,1,-2],[-5,5,-5,0,0,0,-2],[-7,7,-7,0,0,0,-3]] (target:=M6985) (by rfl) n6985
  · exact castRows u v required _ [[-2,3,0,-2,0,0,0],[-1,1,1,-1,0,0,0],[-3,3,0,-2,0,0,0],[-1,1,0,-1,1,0,0],[-1,1,0,-1,0,1,0],[-3,3,0,-3,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M6984) (by rfl) n6984
  · exact castRows u v required _ [[-4,5,0,0,-4,0,-3],[-3,3,1,0,-3,0,-2],[-2,2,0,1,-2,0,-2],[-5,5,0,0,-4,0,-3],[-3,3,0,0,-3,1,-2],[-2,2,0,0,-2,0,-1],[-7,7,0,0,-7,0,-4]] (target:=M4998) (by rfl) n4998
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M7005 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,-2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,0,4,-2,0)]
theorem n7005 : R M7005 G := by
  apply branch u v required M7005 false P38
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M6995) (by rfl) n6995
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M7002) (by rfl) n7002
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M7023 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,2,0,-2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,0,2,0,0)]
theorem n7023 : R M7023 G := by
  apply branch u v required M7023 false P26
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M7016) (by rfl) n7016
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,1],[0,0,0,0,0,1]] (target:=M7021) (by rfl) n7021
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
def M7034 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,-10,8)]
theorem n7034 : R M7034 G := by
  apply branch u v required M7034 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[1,-1,0,1,0,0,-1]] (target:=M6867) (by rfl) n6867
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,1,-1,-1,1],[-1,0,0,1,-1,-1,0]] (target:=M7033) (by rfl) n7033
def M7041 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n7041 : R M7041 G := by
  exact symmetry u v required M7041 M6148 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n6148
def M7044 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-4,2)]
theorem n7044 : R M7044 G := by
  exact symmetry u v required M7044 M5894 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n5894
def M7069 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7069 : R M7069 G := by
  exact symmetry u v required M7069 M1058 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-2],[0,0,1,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,-1]] (by rfl) n1058
#print axioms n6149
end Sun34.PaperC.Five
