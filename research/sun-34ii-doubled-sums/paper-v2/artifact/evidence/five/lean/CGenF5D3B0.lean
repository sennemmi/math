import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M37 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n37 : R M37 G := by
  apply branch u v required M37 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,0,-1,0,0,0],[-1,1,0,1,-1,0,0,0],[-1,1,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0],[-1,1,0,0,-1,0,1,0],[-1,1,0,0,-1,0,0,1],[-1,1,0,0,-1,0,0,0]] (target:=M36) (by rfl) n36
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M64 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n64 : R M64 G := by
  exact symmetry u v required M64 M36 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n36
def M132 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n132 : R M132 G := by
  apply branch u v required M132 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,3,0,0,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-12,0,0,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M98) (by rfl) n98
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-5,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,2,0,0,1,0,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M116) (by rfl) n116
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-5,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,2,0,0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M126) (by rfl) n126
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,2,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M131) (by rfl) n131
def M144 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n144 : R M144 G := by
  apply branch u v required M144 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[-2,2,1,-2,0,0,2,-2],[-1,1,0,0,0,0,1,-1],[-3,3,0,-3,1,0,3,-2],[-2,2,0,-2,0,1,2,-2],[-2,2,0,-2,0,0,3,-2],[-2,2,0,-2,0,0,2,-1],[-3,3,0,-3,0,0,3,-2]] (target:=M142) (by rfl) n142
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M202 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n202 : R M202 G := by
  apply branch u v required M202 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,3,0,0,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M158) (by rfl) n158
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-12,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,1,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M176) (by rfl) n176
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,4,0,-5,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,0,1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M194) (by rfl) n194
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,4,-5,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M201) (by rfl) n201
def M211 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n211 : R M211 G := by
  apply branch u v required M211 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,1,-1],[-2,2,1,0,-2,0,2,-2],[-3,3,0,1,-3,0,3,-2],[-1,1,0,0,0,0,1,-1],[-2,2,0,0,-2,1,2,-2],[-2,2,0,0,-2,0,3,-2],[-2,2,0,0,-2,0,2,-1],[-3,3,0,0,-3,0,3,-2]] (target:=M210) (by rfl) n210
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M290 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,2,0,0,1,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n290 : R M290 G := by
  apply branch u v required M290 true P25
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,-2,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,0,2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,4,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,0,2,0,-1,3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,0,1,2,-1,0,0,-2,1],[-1,0,0,3,-1,0,0,-2,1],[0,0,0,0,1,0,0,0,0],[-1,0,0,2,-1,1,0,-2,1],[-1,0,0,2,-1,0,1,-2,1],[1,0,0,-2,1,0,0,2,0],[0,0,0,0,0,0,0,0,1]] (target:=M289) (by rfl) n289
def M316 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,2,0,0,1,1),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n316 : R M316 G := by
  apply branch u v required M316 true P25
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,-2,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,0,2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,2,1,0,-1,0,0,-1,1],[-1,2,0,1,-1,0,0,-1,1],[0,0,0,0,1,0,0,0,0],[-1,2,0,0,-1,1,0,-1,1],[-1,2,0,0,-1,0,1,-1,1],[1,-2,0,0,1,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M313) (by rfl) n313
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,4,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,0,2,0,-1,3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-2,1,0,0,2,-1] (by decide +kernel) (by rfl)
def M368 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n368 : R M368 G := by
  apply branch u v required M368 true P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,1,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M344) (by rfl) n344
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,-2,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,2,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M349) (by rfl) n349
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,0,-2,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,2,0,1,0,0,-2],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M361) (by rfl) n361
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,2,0,1,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M367) (by rfl) n367
def M379 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n379 : R M379 G := by
  apply branch u v required M379 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,-2,0,1],[1,0,1,1,0,-1,0,0],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[1,0,0,1,0,0,0,0],[1,0,0,1,0,-1,1,0],[1,0,0,1,0,-1,0,1],[3,0,0,3,0,-3,0,2]] (target:=M376) (by rfl) n376
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M397 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,8,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n397 : R M397 G := by
  apply branch u v required M397 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-8,0,0,0,-2,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,0,0,-19,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,-2,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,3,-2,0,0,0,0],[-1,0,0,2,-1,0,0,0,0],[-1,0,0,2,-2,1,0,0,0],[-1,0,0,2,-2,0,1,0,0],[1,0,0,-2,2,0,0,0,1],[0,0,0,0,0,0,0,0,1]] (target:=M396) (by rfl) n396
def M467 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,2,0,0,1,0,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n467 : R M467 G := by
  apply branch u v required M467 true P26
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,-2,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,0,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,0,-12,0,0,4,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,0,1,1,-2,0,0,1,0],[0,0,0,1,0,0,0,0,0],[-1,0,0,1,-1,0,0,1,0],[-1,0,0,1,-2,1,0,1,0],[-1,0,0,1,-2,0,1,1,0],[1,0,0,-1,2,0,0,-1,1],[0,0,0,0,0,0,0,0,1]] (target:=M466) (by rfl) n466
def M496 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,2,0,0,1,0,1),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n496 : R M496 G := by
  apply branch u v required M496 true P26
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,-2,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,2,1,-1,0,0,0,-1,1],[0,0,0,1,0,0,0,0,0],[-1,2,0,-1,1,0,0,-1,1],[-1,2,0,-1,0,1,0,-1,1],[-1,2,0,-1,0,0,1,-1,1],[1,-2,0,1,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M493) (by rfl) n493
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,0,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,2,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,0,-12,0,0,4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,2,0,0,-1,1] (by decide +kernel) (by rfl)
def M558 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n558 : R M558 G := by
  apply branch u v required M558 true P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,1,0,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M528) (by rfl) n528
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,-2,0,0,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M534) (by rfl) n534
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,1,0,0,-2],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M546) (by rfl) n546
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M557) (by rfl) n557
def M565 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n565 : R M565 G := by
  apply branch u v required M565 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,0,2,-2,0,1],[1,0,1,0,1,-1,0,0],[1,0,0,1,1,-1,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[1,0,0,0,1,-1,0,1],[3,0,0,0,3,-3,0,2]] (target:=M563) (by rfl) n563
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M575 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,8,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n575 : R M575 G := by
  apply branch u v required M575 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-8,0,0,0,-2,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,24,0,0,0,-19,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,-2,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,3,-2,0,0,-1,1],[-1,0,0,2,-1,0,0,-1,1],[-1,0,0,2,-2,1,0,-1,1],[-1,0,0,2,-2,0,1,-1,1],[1,0,0,-2,2,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M574) (by rfl) n574
def M632 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n632 : R M632 G := by
  apply branch u v required M632 true P4
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,3,0,0,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,-12,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M602) (by rfl) n602
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,4,-5,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,1,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M614) (by rfl) n614
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M619) (by rfl) n619
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,-4,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M631) (by rfl) n631
def M640 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n640 : R M640 G := by
  apply branch u v required M640 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1,-1],[-1,1,0,0,0,0,1,-1],[-3,3,-3,1,0,0,3,-2],[-2,2,-2,0,1,0,2,-2],[-2,2,-2,0,0,1,2,-2],[-2,2,-2,0,0,0,3,-2],[-2,2,-2,0,0,0,2,-1],[-3,3,-3,0,0,0,3,-2]] (target:=M638) (by rfl) n638
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M706 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,0),(0,0,2,0,0,0,1,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n706 : R M706 G := by
  apply branch u v required M706 true P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-2,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,2,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-2,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,0,-4,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,0,3,-1,0,0,0,-2,1],[0,0,0,1,0,0,0,0,0],[-1,0,2,-1,1,0,0,-2,1],[-1,0,2,-1,0,1,0,-2,1],[-1,0,2,-1,0,0,1,-2,1],[1,0,-2,1,0,0,0,2,0],[0,0,0,0,0,0,0,0,1]] (target:=M704) (by rfl) n704
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-4,0,-1,3,0] (by decide +kernel) (by rfl)
def M738 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,0),(0,0,2,0,0,0,1,1),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n738 : R M738 G := by
  apply branch u v required M738 true P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-2,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [1,-2,2,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,2,1,-1,0,0,0,-1,1],[0,0,0,1,0,0,0,0,0],[-1,2,0,-1,1,0,0,-1,1],[-1,2,0,-1,0,1,0,-1,1],[-1,2,0,-1,0,0,1,-1,1],[1,-2,0,1,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M736) (by rfl) n736
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,0,-4,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-2,1,-1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-4,0,-1,3,-1] (by decide +kernel) (by rfl)
def M762 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n762 : R M762 G := by
  apply branch u v required M762 true P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M748) (by rfl) n748
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,1,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M750) (by rfl) n750
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,1,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M755) (by rfl) n755
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,1,-2],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M761) (by rfl) n761
def M769 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n769 : R M769 G := by
  apply branch u v required M769 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,-2,0,1],[0,0,1,0,0,0,0,0],[1,0,1,1,0,-1,0,0],[1,0,1,0,1,-1,0,0],[1,0,1,0,0,0,0,0],[1,0,1,0,0,-1,1,0],[1,0,1,0,0,-1,0,1],[3,0,3,0,0,-3,0,2]] (target:=M766) (by rfl) n766
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M783 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,8,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n783 : R M783 G := by
  apply branch u v required M783 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,24,0,0,0,-19,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,8,0,0,-2,2,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,-2,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,0,-4,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,-2,2,0,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M782) (by rfl) n782
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,0,4,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-4,4,0,0,2,-1] (by decide +kernel) (by rfl)
def M822 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6)]
theorem n822 : R M822 G := by
  apply branch u v required M822 false P36
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1,0],[0,0,1,0,0,0,0,0],[-1,0,1,0,0,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,1,-1,0,0,-1,0]] (target:=M821) (by rfl) n821
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-2,0] (by decide +kernel) (by rfl)
def M849 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n849 : R M849 G := by
  apply branch u v required M849 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M839) (by rfl) n839
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M844) (by rfl) n844
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M844) (by rfl) n844
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M848) (by rfl) n848
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,1] (by decide +kernel) (by rfl)
def M854 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-6)]
theorem n854 : R M854 G := by
  apply branch u v required M854 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0,0],[1,0,0,1,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,0,0,1],[1,0,-1,1,0,0,0,0]] (target:=M853) (by rfl) n853
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M867 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n867 : R M867 G := by
  apply branch u v required M867 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,2,-1],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,1,-1]] (target:=M848) (by rfl) n848
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M879 : List V := [(1,0,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n879 : R M879 G := by
  apply branch u v required M879 false P22
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,-1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M878) (by rfl) n878
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-3,2,-2,2,0] (by decide +kernel) (by rfl)
def M901 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n901 : R M901 G := by
  exact symmetry u v required M901 M821 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,4,-2],[0,1,0,0,0,0,3,-2],[0,0,0,1,0,0,2,-1],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n821
def M934 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,-2)]
theorem n934 : R M934 G := by
  apply branch u v required M934 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,0,1],[1,-1,1,0,1,0,0,0],[3,-3,0,1,3,0,0,2],[0,0,0,0,1,0,0,0],[2,-2,0,0,2,1,0,1],[2,-2,0,0,2,0,1,1],[1,-1,0,0,1,0,0,1],[4,-4,0,0,4,0,0,3]] (target:=M932) (by rfl) n932
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
def M954 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n954 : R M954 G := by
  exact symmetry u v required M954 M853 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,4,-3],[0,1,0,0,0,0,2,-2],[0,0,0,1,0,0,3,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,0,5,-3]] (by rfl) n853
def M988 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,2)]
theorem n988 : R M988 G := by
  apply branch u v required M988 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1,0],[2,0,-1,2,0,0,-2,1],[2,0,-2,3,0,0,-2,1],[0,0,0,0,1,0,0,0],[2,0,-2,2,0,1,-2,1],[2,0,-2,2,0,0,-1,1],[1,0,-1,1,0,0,-1,1],[3,0,-3,3,0,0,-3,2]] (target:=M987) (by rfl) n987
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
def M1001 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6)]
theorem n1001 : R M1001 G := by
  apply branch u v required M1001 false P27
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,1,0],[1,0,1,-1,1,0,1,0],[1,0,0,0,1,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,-1,1,0,1,0]] (target:=M1000) (by rfl) n1000
def M1029 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n1029 : R M1029 G := by
  apply branch u v required M1029 false P102
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,0,0],[2,0,1,0,2,0,0,0],[2,0,0,1,2,0,0,0],[0,0,0,0,1,0,0,0],[2,0,0,0,2,1,0,0],[2,0,0,0,2,0,1,0],[2,0,0,0,2,0,0,1],[3,0,0,0,3,0,0,1]] (target:=M210) (by rfl) n210
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,2] (by decide +kernel) (by rfl)
def M1052 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1052 : R M1052 G := by
  apply branch u v required M1052 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,8,0,0,0,0,2,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,2,0,0,0,0,-2],[1,0,0,3,0,0,0,0,-2],[0,0,0,0,1,0,0,0,0],[1,0,0,2,0,1,0,0,-2],[1,0,0,2,0,0,1,0,-2],[1,0,0,2,0,0,0,1,-2],[-1,0,0,-2,0,0,0,0,2]] (target:=M1049) (by rfl) n1049
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-16,0,-4,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,-2,2,0,0,0,0,1,-1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1051) (by rfl) n1051
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,-2,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-8,0,8,0,2,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,16,-16,0,-4,0,-6] (by decide +kernel) (by rfl)
def M1065 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,14)]
theorem n1065 : R M1065 G := by
  apply branch u v required M1065 false P106
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,0,1],[1,0,2,0,0,0,0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,-1,0,0,0,0,0],[1,0,1,0,0,0,0,1]] (target:=M853) (by rfl) n853
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M1081 : List V := [(1,0,0,0,0,0,2,4),(0,1,0,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,4),(0,0,0,0,0,2,2,4),(0,0,0,0,0,0,4,8)]
theorem n1081 : R M1081 G := by
  apply branch u v required M1081 false P47
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[2,-2,1,2,0,0,1],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,0],[1,-1,0,1,0,1,0],[-1,1,0,-1,0,0,0],[2,-2,0,2,0,0,1]] (target:=M1074) (by rfl) n1074
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1080) (by rfl) n1080
def M1093 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1093 : R M1093 G := by
  apply branch u v required M1093 true P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,15,0,0,0,0,0,4,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,-4,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,16,0,0,0,0,-8] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-2,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1088) (by rfl) n1088
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-33,32,0,0,8,0,-8,12] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-2,0,2,0,0,0,0,1],[0,0,0,0,0,0,0,0,1]] (target:=M1092) (by rfl) n1092
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,15,0,0,-16,0,-4,4,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,-1,32,-32,0,8,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,-4,4,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,16,-16,0,-4,0,-4] (by decide +kernel) (by rfl)
def M1114 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n1114 : R M1114 G := by
  apply branch u v required M1114 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,1],[-1,1,0,0,-1,0,1],[0,0,0,0,0,0,1]] (target:=M1111) (by rfl) n1111
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,-1,1],[0,0,0,0,0,0,1]] (target:=M1111) (by rfl) n1111
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,0],[0,0,0,0,0,0,1]] (target:=M1113) (by rfl) n1113
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1,1] (by decide +kernel) (by rfl)
def M1117 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,2)]
theorem n1117 : R M1117 G := by
  apply branch u v required M1117 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0,-1],[-2,2,1,-2,0,0,0,-1],[-3,3,0,-2,0,0,0,-1],[0,0,0,0,1,0,0,0],[-2,2,0,-2,0,1,0,-1],[-2,2,0,-2,0,0,1,-1],[-1,1,0,-1,0,0,0,0],[-3,3,0,-3,0,0,0,-1]] (target:=M987) (by rfl) n987
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1163 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1163 : R M1163 G := by
  apply branch u v required M1163 true P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-25,0,0,0,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,24,0,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,-2,0,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1158) (by rfl) n1158
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,0,-36,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,3,0,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,0,24,0,0,6,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,-24,0,6,-6,0,-9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,0,-2,0,2,0,0,0,2],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1162) (by rfl) n1162
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,-24,24,0,-6,0,9] (by decide +kernel) (by rfl)
def M1170 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,8,-6)]
theorem n1170 : R M1170 G := by
  apply branch u v required M1170 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,-2,2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,2,0],[1,0,1,-1,1,0,1,0],[3,0,0,-2,3,0,3,0],[0,0,0,0,1,0,0,0],[2,0,0,-2,2,1,2,0],[2,0,0,-2,2,0,3,0],[3,0,0,-3,3,0,3,1],[4,0,0,-4,4,0,4,1]] (target:=M1169) (by rfl) n1169
def M1185 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n1185 : R M1185 G := by
  apply branch u v required M1185 false P22
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1111) (by rfl) n1111
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-1,2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,1,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-3,2,-2,3,1] (by decide +kernel) (by rfl)
def M1202 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n1202 : R M1202 G := by
  apply branch u v required M1202 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M1195) (by rfl) n1195
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M1199) (by rfl) n1199
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,1,1],[-1,1,-1,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M1199) (by rfl) n1199
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,0],[0,0,0,0,0,0,1]] (target:=M1201) (by rfl) n1201
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M1220 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n1220 : R M1220 G := by
  apply branch u v required M1220 false P79
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1218) (by rfl) n1218
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M1235 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n1235 : R M1235 G := by
  apply branch u v required M1235 false P38
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1228) (by rfl) n1228
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1233) (by rfl) n1233
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1244 : List V := [(1,0,0,0,0,2,0,0),(0,1,-1,0,0,2,0,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n1244 : R M1244 G := by
  apply branch u v required M1244 false P79
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,1],[-1,0,-1,0,0,1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1239) (by rfl) n1239
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
def M1254 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n1254 : R M1254 G := by
  exact symmetry u v required M1254 M682 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1,-1,0],[0,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[0,0,0,0,2,-1,0],[0,0,0,0,0,0,1]] (by rfl) n682
#print axioms n37
end Sun34.PaperC.Five
