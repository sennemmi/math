import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M1286 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n1286 : R M1286 G := by
  apply branch u v required M1286 false P13
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1284) (by rfl) n1284
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M1296 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n1296 : R M1296 G := by
  apply branch u v required M1296 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1294) (by rfl) n1294
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1316 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1316 : R M1316 G := by
  apply branch u v required M1316 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,0,-4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,-2,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,1]] (target:=M1313) (by rfl) n1313
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-16,0,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,2,0,-2,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,-2,0,2,0,0,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1315) (by rfl) n1315
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,-2,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-8,8,0,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,16,0,-16,0,-4,4,-10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-8,8,0,2,0,2] (by decide +kernel) (by rfl)
def M1334 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,4)]
theorem n1334 : R M1334 G := by
  apply branch u v required M1334 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1,1],[-1,1,1,-1,0,0,-1,1],[-2,2,0,-1,0,0,-1,2],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,1,-1,1],[-1,1,0,-1,0,0,0,1],[0,0,0,0,0,0,0,1],[-2,2,0,-2,0,0,-1,2]] (target:=M987) (by rfl) n987
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1350 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n1350 : R M1350 G := by
  apply branch u v required M1350 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,1,0],[1,0,0,1,0,-1,0,0,0]] (target:=M1349) (by rfl) n1349
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,0,27,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,1,0],[-1,1,-1,0,0,0,-1,0,0]] (target:=M1349) (by rfl) n1349
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,27,0,0,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,0,6,0,-6,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,0,-3,0] (by decide +kernel) (by rfl)
def M1367 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1367 : R M1367 G := by
  apply branch u v required M1367 true P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,3,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,24,0,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,-2,0,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1364) (by rfl) n1364
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,0,-36,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,-24,0,0,-6,0,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,0,-12,0,0,-3,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,0,-24,0,0,6,-15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,-24,0,6,-6,0,-9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,0,-2,0,2,0,0,0,2],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1366) (by rfl) n1366
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,-24,24,0,-6,0,9] (by decide +kernel) (by rfl)
def M1405 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0)]
theorem n1405 : R M1405 G := by
  apply branch u v required M1405 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1388) (by rfl) n1388
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1399) (by rfl) n1399
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1404) (by rfl) n1404
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M1427 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,4),(0,0,0,0,0,0,0,10)]
theorem n1427 : R M1427 G := by
  apply branch u v required M1427 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,-4,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-9,8,0,0,8,0,-4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,0,-8,0,-8,4,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,-1,2,0,-1,0,-1,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0,1,-1],[0,0,0,0,0,0,0,0,1]] (target:=M1426) (by rfl) n1426
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,4,-4,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,0,-4,-2,2] (by decide +kernel) (by rfl)
def M1446 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1446 : R M1446 G := by
  apply branch u v required M1446 true P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,3,-9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[-1,0,-2,0,0,0,0,0,1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1443) (by rfl) n1443
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,24,0,0,6,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,0,-36,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,-3,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,-24,0,0,-6,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,0,-24,0,0,6,-15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,24,0,-6,6,0,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,0,24,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,0,-2,2,0,0,0,2],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1445) (by rfl) n1445
def M1452 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,-2)]
theorem n1452 : R M1452 G := by
  apply branch u v required M1452 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,0,1],[3,-3,1,0,3,0,0,2],[1,-1,0,1,1,0,0,0],[0,0,0,0,1,0,0,0],[2,-2,0,0,2,1,0,1],[2,-2,0,0,2,0,1,1],[1,-1,0,0,1,0,0,1],[4,-4,0,0,4,0,0,3]] (target:=M1451) (by rfl) n1451
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,2] (by decide +kernel) (by rfl)
def M1489 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n1489 : R M1489 G := by
  exact symmetry u v required M1489 M1000 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,4,-2],[0,1,0,0,0,0,2,-1],[0,0,0,1,0,0,3,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1000
def M1502 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1502 : R M1502 G := by
  apply branch u v required M1502 true P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-25,0,0,0,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,-36,0,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[-1,0,0,-2,0,0,0,0,1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1498) (by rfl) n1498
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,0,6,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,0,24,0,6,0,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,3,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,-24,0,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,-2,0,2,0,1,0,-1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1501) (by rfl) n1501
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,-24,24,-6,6,0,-9] (by decide +kernel) (by rfl)
def M1528 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,4),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,4)]
theorem n1528 : R M1528 G := by
  apply branch u v required M1528 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,2,-1,0,0,0],[-1,0,0,1,0,0,0,0],[-1,0,0,1,-1,1,0,0],[-1,0,0,1,-1,0,1,0],[0,0,0,0,0,0,0,1],[-2,0,0,2,-2,0,1,0]] (target:=M1527) (by rfl) n1527
def M1537 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n1537 : R M1537 G := by
  exact symmetry u v required M1537 M987 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-2],[0,1,0,0,0,0,3,-2],[0,0,0,1,0,0,4,-3],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,1,3,-2],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,0,5,-3]] (by rfl) n987
def M1553 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6)]
theorem n1553 : R M1553 G := by
  apply branch u v required M1553 false P27
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,-1,1,0,0,0,0,1]] (target:=M1551) (by rfl) n1551
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M1569 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1569 : R M1569 G := by
  apply branch u v required M1569 true P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-25,0,0,0,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,-36,0,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,24,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-2,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1565) (by rfl) n1565
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,3,0,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,0,0,24,0,6,-6,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,0,-2,2,0,1,0,0,-1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1568) (by rfl) n1568
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,0,-24,0,-6,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,24,-24,6,-6,0,-9] (by decide +kernel) (by rfl)
def M1628 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,2,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n1628 : R M1628 G := by
  apply branch u v required M1628 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,3,0,0,0,1,-1],[4,-4,5,0,0,0,2,-2],[1,-1,1,1,0,0,0,-1],[2,-2,2,0,1,0,1,-1],[3,-3,3,0,0,1,1,-1],[3,-3,3,0,0,0,2,-1],[4,-4,4,0,0,0,2,-1],[6,-6,6,0,0,0,3,-2]] (target:=M1626) (by rfl) n1626
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,3,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,-3,5,1] (by decide +kernel) (by rfl)
def M1633 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-4)]
theorem n1633 : R M1633 G := by
  apply branch u v required M1633 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,-3,0,0,1,1],[-2,0,1,-2,0,0,1,0],[-5,0,0,-4,0,0,2,1],[-1,0,0,-1,1,0,0,0],[-3,0,0,-3,0,1,1,1],[-3,0,0,-3,0,0,2,1],[-2,0,0,-2,0,0,1,1],[-6,0,0,-6,0,0,3,2]] (target:=M932) (by rfl) n932
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,3,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M1703 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-4)]
theorem n1703 : R M1703 G := by
  apply branch u v required M1703 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,0,1,1],[-2,0,1,0,-2,0,1,0],[-1,0,0,1,-1,0,0,0],[-5,0,0,0,-4,0,2,1],[-3,0,0,0,-3,1,1,1],[-3,0,0,0,-3,0,2,1],[-2,0,0,0,-2,0,1,1],[-6,0,0,0,-6,0,3,2]] (target:=M1702) (by rfl) n1702
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,3,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M1739 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n1739 : R M1739 G := by
  exact symmetry u v required M1739 M1551 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,4,-2],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,3,-2],[0,0,1,0,0,0,2,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1551
def M1750 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1750 : R M1750 G := by
  apply branch u v required M1750 true P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-25,0,0,0,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[-1,0,-2,0,0,0,0,0,1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1746) (by rfl) n1746
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,-36,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,0,6,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,24,0,0,6,0,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,3,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,24,0,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,0,24,-6,6,0,-9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,0,-2,2,0,1,0,-1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1749) (by rfl) n1749
def M1771 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,4)]
theorem n1771 : R M1771 G := by
  apply branch u v required M1771 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,0],[-1,0,2,0,-1,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,1,0,0,0,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,0,0,0,1],[-2,0,2,0,-2,0,1,0]] (target:=M1770) (by rfl) n1770
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M1778 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n1778 : R M1778 G := by
  exact symmetry u v required M1778 M1527 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-2],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,4,-3],[0,0,1,0,0,0,3,-2],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,1,3,-2],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,0,5,-3]] (by rfl) n1527
def M1792 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n1792 : R M1792 G := by
  exact symmetry u v required M1792 M1770 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-2],[0,1,0,0,0,0,4,-3],[0,0,0,1,0,0,1,-1],[0,0,1,0,0,0,3,-2],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,1,3,-2],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,0,5,-3]] (by rfl) n1770
def M1807 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1807 : R M1807 G := by
  apply branch u v required M1807 true P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-25,0,0,0,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,24,0,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,-36,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-2,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1803) (by rfl) n1803
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,3,0,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,0,0,24,0,6,-6,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,0,-2,2,0,0,0,0,2],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1806) (by rfl) n1806
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,0,-24,6,-6,0,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,24,-24,0,-6,0,9] (by decide +kernel) (by rfl)
def M1856 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n1856 : R M1856 G := by
  apply branch u v required M1856 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,3,-1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,3,0,0,1,-1],[1,-1,1,1,0,0,0,-1],[4,-4,0,5,0,0,2,-2],[2,-2,0,2,1,0,1,-1],[3,-3,0,3,0,1,1,-1],[3,-3,0,3,0,0,2,-1],[4,-4,0,4,0,0,2,-1],[6,-6,0,6,0,0,3,-2]] (target:=M1854) (by rfl) n1854
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,-3,5,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M1861 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-4)]
theorem n1861 : R M1861 G := by
  apply branch u v required M1861 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,-3,0,0,0,1,1],[-5,0,-4,0,0,0,2,1],[-2,0,-2,1,0,0,1,0],[-1,0,-1,0,1,0,0,0],[-3,0,-3,0,0,1,1,1],[-3,0,-3,0,0,0,2,1],[-2,0,-2,0,0,0,1,1],[-6,0,-6,0,0,0,3,2]] (target:=M1451) (by rfl) n1451
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,3,-1,-1] (by decide +kernel) (by rfl)
def M1916 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,2,4,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n1916 : R M1916 G := by
  apply branch u v required M1916 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,3,0,0,1,-1],[2,-2,1,2,0,0,1,-1],[4,-4,0,5,0,0,2,-2],[1,-1,0,1,1,0,0,-1],[3,-3,0,3,0,1,1,-1],[3,-3,0,3,0,0,2,-1],[4,-4,0,4,0,0,2,-1],[6,-6,0,6,0,0,3,-2]] (target:=M1169) (by rfl) n1169
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,3,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M1924 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-4)]
theorem n1924 : R M1924 G := by
  apply branch u v required M1924 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,0,1,1],[-1,0,1,0,-1,0,0,0],[-2,0,0,1,-2,0,1,0],[-5,0,0,0,-4,0,2,1],[-3,0,0,0,-3,1,1,1],[-3,0,0,0,-3,0,2,1],[-2,0,0,0,-2,0,1,1],[-6,0,0,0,-6,0,3,2]] (target:=M1923) (by rfl) n1923
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,3,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,-3,5,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
def M1945 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1945 : R M1945 G := by
  apply branch u v required M1945 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,0,0,2,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,0,1,2,0,0,0,-2],[1,0,0,0,3,0,0,0,-2],[1,0,0,0,2,1,0,0,-2],[1,0,0,0,2,0,1,0,-2],[1,0,0,0,2,0,0,1,-2],[-1,0,0,0,-2,0,0,0,2]] (target:=M1942) (by rfl) n1942
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,8,0,0,-2,2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[1,-2,0,2,0,0,0,1,-1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1944) (by rfl) n1944
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-8,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,2,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,0,-4,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,8,-8,0,0,2,0] (by decide +kernel) (by rfl)
def M1996 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n1996 : R M1996 G := by
  exact symmetry u v required M1996 M1854 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-2],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,4,-2],[0,0,1,0,0,0,2,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1854
def M2011 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,-4)]
theorem n2011 : R M2011 G := by
  apply branch u v required M2011 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,0],[-1,0,2,0,-1,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,1,0,0,0,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,1,0,-1,0,1,0],[-2,0,2,0,-2,0,1,1],[-2,0,2,0,-2,0,1,0]] (target:=M1626) (by rfl) n1626
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,1] (by decide +kernel) (by rfl)
def M2024 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2024 : R M2024 G := by
  exact symmetry u v required M2024 M1702 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-1],[0,1,0,0,0,0,2,-1],[0,0,0,1,0,0,1,-1],[0,0,1,0,0,0,4,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,5,-1]] (by rfl) n1702
def M2088 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n2088 : R M2088 G := by
  apply branch u v required M2088 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,7,-1,0,0,-6,0,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,2,0,0,-1,0,1,-1],[0,0,0,1,0,0,0,0,0],[1,0,1,0,1,-1,0,1,-1],[1,0,1,0,0,0,0,1,-1],[1,0,1,0,0,-1,1,1,-1],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,1,0,-1,1]] (target:=M1626) (by rfl) n1626
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,-1],[0,0,0,1,0,0,0,0,0],[1,-1,0,1,1,0,1,0,-1],[1,-1,0,1,0,1,1,0,-1],[1,-1,0,1,0,0,2,0,-1],[0,0,0,0,0,0,0,1,0],[-1,1,0,-1,0,0,-1,0,1]] (target:=M1626) (by rfl) n1626
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,6,0,0,6,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,5,0,-6,0,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,3,0,0] (by decide +kernel) (by rfl)
def M2121 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n2121 : R M2121 G := by
  apply branch u v required M2121 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2109) (by rfl) n2109
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2114) (by rfl) n2114
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2120) (by rfl) n2120
def M2147 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-8),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,-4)]
theorem n2147 : R M2147 G := by
  apply branch u v required M2147 false P90
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,0,0],[1,0,0,1,0,1,0,0],[1,0,-1,2,0,1,0,0],[1,0,-1,1,1,1,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,1,0,1],[1,0,-1,1,0,1,0,0]] (target:=M1854) (by rfl) n1854
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M2151 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n2151 : R M2151 G := by
  exact symmetry u v required M2151 M210 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n210
def M2177 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n2177 : R M2177 G := by
  exact symmetry u v required M2177 M1169 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-2],[0,1,0,0,0,0,2,-1],[0,0,0,1,0,0,4,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1169
def M2200 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2)]
theorem n2200 : R M2200 G := by
  apply branch u v required M2200 false P104
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1,0],[1,0,0,1,0,0,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,1,0,0,-1,0]] (target:=M563) (by rfl) n563
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M2219 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,6,-6)]
theorem n2219 : R M2219 G := by
  apply branch u v required M2219 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,-2,0,1],[1,0,1,1,-1,0,0],[0,0,0,1,0,0,0],[1,0,0,1,0,0,0],[1,0,0,1,-1,1,0],[1,0,0,1,-1,0,1],[3,0,0,3,-3,0,2]] (target:=M2212) (by rfl) n2212
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2218) (by rfl) n2218
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M2228 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,2,2,-4),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-6)]
theorem n2228 : R M2228 G := by
  apply branch u v required M2228 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1,0],[0,0,1,0,0,0,0,0],[-2,0,2,-1,0,2,-1,-1],[-3,0,3,-3,1,3,-2,-1],[-3,0,3,-3,0,4,-2,-1],[-3,0,3,-3,0,3,-1,-1],[-2,0,2,-2,0,2,-1,0],[-4,0,4,-4,0,4,-2,-1]] (target:=M2227) (by rfl) n2227
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,0,-1] (by decide +kernel) (by rfl)
def M2263 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n2263 : R M2263 G := by
  apply branch u v required M2263 false P22
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2252) (by rfl) n2252
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2256) (by rfl) n2256
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2262) (by rfl) n2262
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,2,-2,1,0] (by decide +kernel) (by rfl)
def M2290 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,4,-8),(0,0,0,0,0,4,4,-8)]
theorem n2290 : R M2290 G := by
  apply branch u v required M2290 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1],[1,-1,2,0,0,1,-1],[2,-2,2,1,0,2,-1],[1,-1,1,0,1,1,-1],[1,-1,1,0,0,2,-1],[1,-1,1,0,0,1,0],[2,-2,2,0,0,2,-1]] (target:=M2283) (by rfl) n2283
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,1,-1],[-1,0,1,-1,1,1,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,-1,0,1,-1]] (target:=M2289) (by rfl) n2289
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M2310 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2310 : R M2310 G := by
  exact symmetry u v required M2310 M376 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n376
def M2339 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2339 : R M2339 G := by
  exact symmetry u v required M2339 M2227 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-1],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,3,-1],[0,0,1,0,0,0,4,-1],[0,0,0,0,1,0,3,-1],[0,0,0,0,0,1,3,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,5,-1]] (by rfl) n2227
def M2392 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n2392 : R M2392 G := by
  exact symmetry u v required M2392 M638 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1]] (by rfl) n638
def M2427 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2427 : R M2427 G := by
  exact symmetry u v required M2427 M1923 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-1],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,2,-1],[0,0,1,0,0,0,4,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,5,-1]] (by rfl) n1923
def M2488 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n2488 : R M2488 G := by
  apply branch u v required M2488 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,0,-9,9,0,-9,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,-1],[1,-1,1,0,1,0,1,0,-1],[1,-1,1,0,0,1,1,0,-1],[1,-1,1,0,0,0,2,0,-1],[0,0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,-1,0,1]] (target:=M1923) (by rfl) n1923
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,0,9,0,0,9,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2,-1] (by decide +kernel) (by rfl)
#print axioms n1286
end Sun34.PaperC.Five
