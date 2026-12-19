import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8381 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8381 : R M8381 G := by
  apply branch u v required M8381 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M4270) (by rfl) n4270
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,0,1],[0,0,0,1,0,0],[-1,0,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8380) (by rfl) n8380
def M8435 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-2,0,0)]
theorem n8435 : R M8435 G := by
  apply branch u v required M8435 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,-1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M8422) (by rfl) n8422
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M8430) (by rfl) n8430
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M8434) (by rfl) n8434
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0] (by decide +kernel) (by rfl)
def M8445 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n8445 : R M8445 G := by
  apply branch u v required M8445 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,0],[1,0,0,-1,2,0,0],[1,0,0,-1,1,1,0],[2,0,0,-2,2,1,0],[0,0,0,0,0,0,1]] (target:=M8444) (by rfl) n8444
def M8488 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,-4,2)]
theorem n8488 : R M8488 G := by
  apply branch u v required M8488 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,-1],[0,0,1,0,0,0],[-1,-1,0,1,0,-1],[1,1,0,0,1,1],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M8380) (by rfl) n8380
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,1],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M8474) (by rfl) n8474
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M8487) (by rfl) n8487
def M8495 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n8495 : R M8495 G := by
  apply branch u v required M8495 false P48
  apply ten
  · exact castRows u v required _ [[4,5,0,0,0,0,-4,-2],[0,0,1,0,0,0,0,0],[1,1,0,1,0,0,-1,-1],[3,3,0,0,1,0,-3,-2],[1,1,0,0,0,1,-1,-1],[5,5,0,0,0,0,-4,-2],[3,3,0,0,0,0,-3,-1],[5,5,0,0,0,0,-5,-2]] (target:=M8490) (by rfl) n8490
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-2] (by decide +kernel) (by rfl)
def M8517 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-2,-2)]
theorem n8517 : R M8517 G := by
  exact symmetry u v required M8517 M5916 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,1],[0,0,1,0,0,2],[0,1,0,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n5916
def M8546 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-4,4,2),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,2,-4,0)]
theorem n8546 : R M8546 G := by
  apply branch u v required M8546 false P86
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M8531) (by rfl) n8531
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0],[-2,2,1,-2,0,0],[-3,3,0,-2,0,0],[-1,1,0,-1,1,0],[2,-2,0,2,0,1],[1,-1,0,1,0,0]] (target:=M8540) (by rfl) n8540
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1],[-2,0,3,-2,0,2],[-2,0,2,-1,0,2],[-1,0,1,-1,1,1],[1,0,-1,1,0,0],[-1,0,1,-1,0,1]] (target:=M8545) (by rfl) n8545
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M8556 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,-8,10),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,-4,2)]
theorem n8556 : R M8556 G := by
  apply branch u v required M8556 false P12
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,-1],[-1,0,1,-1,0,0,-1],[-1,0,0,0,0,0,-1],[-1,0,0,-1,1,0,-1],[0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0],[-1,0,0,-1,0,0,-1]] (target:=M8555) (by rfl) n8555
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,-1],[1,0,1,-1,1,0,-1],[1,0,0,0,1,0,-1],[1,0,0,-1,2,0,-1],[0,0,0,0,0,1,0],[1,0,0,-1,1,0,0],[1,0,0,-1,1,0,-1]] (target:=M8485) (by rfl) n8485
def M8605 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-4,4,2),(0,0,0,0,4,-2,0,0)]
theorem n8605 : R M8605 G := by
  apply branch u v required M8605 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M8574) (by rfl) n8574
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-2,2,-1,0,0,-1],[-1,1,-1,1,0,-1],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M8585) (by rfl) n8585
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M8596) (by rfl) n8596
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[1,0,-1,2,0,0],[2,0,-2,2,1,0],[1,0,-1,1,0,1],[1,0,-1,1,0,0]] (target:=M8603) (by rfl) n8603
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M8648 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-4,6,2),(0,0,0,0,4,-2,2,0)]
theorem n8648 : R M8648 G := by
  apply branch u v required M8648 false P88
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-2,0,-2,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M8618) (by rfl) n8618
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M8628) (by rfl) n8628
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[-3,3,0,-3,1,0],[-1,1,0,-1,0,1],[1,-1,0,1,0,0]] (target:=M8636) (by rfl) n8636
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[-2,2,1,0,-2,-1],[-1,1,0,1,-1,-1],[-1,1,0,0,0,-1],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M8645) (by rfl) n8645
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M8676 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,2),(0,0,1,0,2,-2,0,0),(0,0,0,1,-2,-2,0,2),(0,0,0,0,0,0,2,0)]
theorem n8676 : R M8676 G := by
  apply branch u v required M8676 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,0],[0,0,0,0,0,1]] (target:=M8657) (by rfl) n8657
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,0],[0,0,0,0,0,1]] (target:=M8666) (by rfl) n8666
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,-1],[-1,1,0,0,-1,-1],[0,0,0,0,0,1]] (target:=M8673) (by rfl) n8673
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
def M8688 : List V := [(1,0,0,0,0,4,-6,0),(0,1,0,0,0,6,-10,0),(0,0,1,0,0,2,-4,0),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,4,-6,-2),(0,0,0,0,0,8,-12,-2)]
theorem n8688 : R M8688 G := by
  apply branch u v required M8688 false P40
  apply ten
  · exact castRows u v required _ [[-3,-2,0,0,0,3,0],[-5,-5,1,0,0,5,0],[-2,-2,0,1,0,2,0],[-1,-1,0,0,1,1,0],[-3,-3,0,0,0,4,0],[-6,-6,0,0,0,6,1],[-1,-1,0,0,0,1,0]] (target:=M8683) (by rfl) n8683
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0] (by decide +kernel) (by rfl)
def M8728 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,6),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-4)]
theorem n8728 : R M8728 G := by
  apply branch u v required M8728 false P25
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,-1],[1,-1,1,1,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,-1]] (target:=M8723) (by rfl) n8723
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,-1]] (target:=M8726) (by rfl) n8726
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8734 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,2)]
theorem n8734 : R M8734 G := by
  exact symmetry u v required M8734 M2002 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,-1],[0,0,0,1,0,1],[0,1,0,0,0,0],[0,0,1,0,0,-2],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n2002
def M8769 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,0,0,-2)]
theorem n8769 : R M8769 G := by
  apply branch u v required M8769 false P73
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[2,2,1,0,0,0],[-1,-1,0,1,0,0],[1,1,0,0,1,0],[0,0,0,0,0,1],[1,1,0,0,0,0]] (target:=M8746) (by rfl) n8746
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,0],[-1,0,0,0,0,0],[1,0,0,1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M8758) (by rfl) n8758
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[1,-1,1,1,0,1],[-1,1,-1,0,1,-1],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M8758) (by rfl) n8758
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-2,2,1,0,-2,0],[1,-1,0,1,1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M8767) (by rfl) n8767
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M8784 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,0,0)]
theorem n8784 : R M8784 G := by
  apply branch u v required M8784 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-2,-2,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M8775) (by rfl) n8775
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M8783) (by rfl) n8783
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-2,0,1,2,-2,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M8775) (by rfl) n8775
def M8814 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-6,2)]
theorem n8814 : R M8814 G := by
  apply branch u v required M8814 false P104
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,1,-1],[-1,-1,0,0,0,0,1],[-1,-1,0,0,0,-1,2],[1,1,0,0,0,1,-1]] (target:=M8807) (by rfl) n8807
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,0,0],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,0,0],[3,0,0,3,0,1,0],[3,0,0,3,0,0,1],[1,0,0,1,0,0,0]] (target:=M8811) (by rfl) n8811
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,0],[2,0,-2,2,0,1,0],[2,0,-2,2,0,0,1],[1,0,-1,1,0,0,0]] (target:=M8813) (by rfl) n8813
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[-1,0,0,1,-1,0,0]] (target:=M8807) (by rfl) n8807
def M8830 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,-8,4),(0,0,0,0,0,2,-6,2)]
theorem n8830 : R M8830 G := by
  apply branch u v required M8830 false P15
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,1,-1],[-1,1,-1,0,0,0,0],[-1,1,-1,0,0,0,-1]] (target:=M8826) (by rfl) n8826
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,-1],[1,0,-1,1,0,0,0],[1,0,-1,1,0,0,-1]] (target:=M8829) (by rfl) n8829
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,-1,0] (by decide +kernel) (by rfl)
def M8852 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,0,-2)]
theorem n8852 : R M8852 G := by
  exact symmetry u v required M8852 M6163 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,-1],[0,0,0,1,0,-3],[0,1,0,0,0,0],[0,0,1,0,0,-2],[0,0,0,0,1,1],[0,0,0,0,0,-1]] (by rfl) n6163
def M8895 : List V := [(1,0,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n8895 : R M8895 G := by
  apply branch u v required M8895 false P8
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,-1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,1,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7301) (by rfl) n7301
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,-1,1,0,0],[1,0,-1,1,-1,1],[1,0,-1,1,-1,0]] (target:=M8894) (by rfl) n8894
def M8917 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,4,-4,2),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,6,-10,4)]
theorem n8917 : R M8917 G := by
  apply branch u v required M8917 false P81
  apply ten
  · exact castRows u v required _ [[-2,-1,0,0,0,-2,0],[-1,-1,1,0,0,-1,0],[2,2,0,1,0,2,0],[1,1,0,0,1,1,0],[2,2,0,0,0,3,0],[5,5,0,0,0,5,1],[1,1,0,0,0,1,0]] (target:=M8905) (by rfl) n8905
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,0,1,0,-1],[2,0,0,1,2,0,-2],[2,0,0,0,3,0,-2],[3,0,0,0,3,1,-2],[2,0,0,0,2,0,-1],[3,0,0,0,3,0,-2]] (target:=M8914) (by rfl) n8914
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,0],[-1,0,1,1,-1,0,0],[2,0,0,-1,2,0,0],[1,0,0,-1,2,0,0],[2,0,0,-2,2,1,0],[5,0,0,-5,5,0,1],[1,0,0,-1,1,0,0]] (target:=M8905) (by rfl) n8905
def M8940 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,8,-4),(0,0,0,0,2,0,-4,2)]
theorem n8940 : R M8940 G := by
  apply branch u v required M8940 false P87
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M8931) (by rfl) n8931
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0],[-3,0,1,3,-3,0],[-3,0,0,4,-3,0],[-4,0,0,4,-3,0],[2,0,0,-2,2,1],[1,0,0,-1,1,0]] (target:=M8939) (by rfl) n8939
def M8951 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n8951 : R M8951 G := by
  apply branch u v required M8951 false P38
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[3,0,1,3,0,-3,0,-2],[4,0,0,5,0,-4,0,-2],[1,0,0,1,1,-1,0,-1],[5,0,0,5,0,-4,0,-2],[2,0,0,2,0,-2,1,-1],[3,0,0,3,0,-3,0,-1],[5,0,0,5,0,-5,0,-2]] (target:=M8948) (by rfl) n8948
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,0,-4,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,0,8,0,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M8980 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,6,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n8980 : R M8980 G := by
  apply branch u v required M8980 false P8
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M8971) (by rfl) n8971
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1],[1,0,1,-1,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[1,0,0,-1,1,-1]] (target:=M8979) (by rfl) n8979
def M8996 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,4,-8,2),(0,0,0,0,0,6,-10,4)]
theorem n8996 : R M8996 G := by
  apply branch u v required M8996 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,-1],[-1,1,1,-1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,-1],[-1,1,0,-1,0,0,0],[-3,3,0,-3,0,0,-1]] (target:=M8995) (by rfl) n8995
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
def M9003 : List V := [(1,0,0,0,0,0,-4,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-8,10),(0,0,0,1,0,0,-6,8),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,-6,4)]
theorem n9003 : R M9003 G := by
  apply branch u v required M9003 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,-1],[0,0,1,0,0,0,0],[-1,-1,0,1,0,0,-1],[-1,-1,0,0,1,0,-1],[0,0,0,0,0,1,0],[-1,-1,0,0,0,0,0],[-1,-1,0,0,0,0,-1]] (target:=M9002) (by rfl) n9002
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,2,0] (by decide +kernel) (by rfl)
def M9018 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-2,6,-2),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-4,8,-2),(0,0,0,0,2,2,-4,0)]
theorem n9018 : R M9018 G := by
  apply branch u v required M9018 false P95
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M9013) (by rfl) n9013
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0],[-3,0,4,0,-3,0],[-3,0,3,1,-3,0],[-4,0,4,0,-3,0],[2,0,-2,0,2,1],[1,0,-1,0,1,0]] (target:=M9017) (by rfl) n9017
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
def M9043 : List V := [(1,0,0,0,0,4,4,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,4,-10)]
theorem n9043 : R M9043 G := by
  apply branch u v required M9043 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,1,0],[-1,0,1,0,-1,-1,1]] (target:=M9035) (by rfl) n9035
  · exact castRows u v required _ [[-2,1,0,2,-2,-2,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,-1,0],[-1,0,0,1,0,-1,0],[-1,0,0,1,-1,0,0],[-2,0,0,2,-2,-2,1],[-3,0,0,3,-3,-3,1]] (target:=M9042) (by rfl) n9042
def M9121 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,6,0,-8),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n9121 : R M9121 G := by
  exact symmetry u v required M9121 M8444 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,-1],[0,1,0,0,0,0,1],[0,0,0,1,0,0,0],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-4],[0,0,0,0,0,1,-5],[0,0,0,0,0,0,-1]] (by rfl) n8444
def M9123 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n9123 : R M9123 G := by
  exact symmetry u v required M9123 M7174 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n7174
def M9228 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n9228 : R M9228 G := by
  apply branch u v required M9228 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1,-1],[0,0,1,0,0,0],[-1,1,-1,1,-1,-1],[-1,1,-1,0,0,-1],[-2,2,-2,0,-1,-1],[-2,2,-2,0,-1,-2]] (target:=M9213) (by rfl) n9213
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M9214) (by rfl) n9214
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9225) (by rfl) n9225
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
def M9272 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,-2,6),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,2,-8)]
theorem n9272 : R M9272 G := by
  apply branch u v required M9272 false P36
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[-1,0,-1,0,0,1,1],[1,0,1,0,0,-1,0]] (target:=M9265) (by rfl) n9265
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,1],[1,0,0,1,0,0,1],[0,0,0,0,0,0,1],[1,0,0,1,0,-1,1]] (target:=M9267) (by rfl) n9267
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M9331 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,0,0,4),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9331 : R M9331 G := by
  apply branch u v required M9331 false P72
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,-1],[0,0,0,0,1,0,0],[1,1,0,0,0,0,-1],[-2,-2,0,0,0,1,2],[0,0,0,0,0,0,1]] (target:=M9326) (by rfl) n9326
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M9328) (by rfl) n9328
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M9340 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,4,2,0,-4),(0,0,0,1,4,0,0,-2),(0,0,0,0,6,2,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n9340 : R M9340 G := by
  exact symmetry u v required M9340 M6877 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,1,0,0,0,1],[0,0,1,0,0,-2],[0,0,0,0,1,-4],[0,0,0,0,0,-1]] (by rfl) n6877
def M9370 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,2,2),(0,0,0,1,2,0,0,2),(0,0,0,0,4,-2,0,0)]
theorem n9370 : R M9370 G := by
  apply branch u v required M9370 false P88
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M9353) (by rfl) n9353
  · exact castRows u v required _ [[1,1,0,1,0,-1],[0,0,1,0,0,0],[-1,0,0,0,0,0],[1,0,0,1,1,-1],[-1,0,0,-1,0,1],[-2,0,0,-2,0,1]] (target:=M9359) (by rfl) n9359
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,1,0]] (target:=M9366) (by rfl) n9366
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,0]] (target:=M9366) (by rfl) n9366
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M9396 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,-2,0,0,0),(0,0,0,0,0,2,0,2)]
theorem n9396 : R M9396 G := by
  apply branch u v required M9396 false P65
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,1],[-1,0,0,-1,1,1],[-1,0,0,-1,0,1],[0,0,0,0,0,1]] (target:=M9382) (by rfl) n9382
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,0],[0,0,0,0,0,1]] (target:=M9393) (by rfl) n9393
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,0,0,0,1]] (target:=M9382) (by rfl) n9382
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M9405 : List V := [(1,0,0,0,0,6,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,4,-2,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,8,-4,2)]
theorem n9405 : R M9405 G := by
  apply branch u v required M9405 false P41
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,-1],[0,0,1,0,0,0,0],[1,0,0,2,0,-1,0],[2,0,0,2,1,-2,0],[1,0,0,1,0,0,0],[3,0,0,3,0,-3,1],[4,0,0,4,0,-4,1]] (target:=M9401) (by rfl) n9401
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,1] (by decide +kernel) (by rfl)
def M9448 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0)]
theorem n9448 : R M9448 G := by
  apply branch u v required M9448 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,1]] (target:=M9446) (by rfl) n9446
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
def M9526 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,2,2,-4),(0,0,0,0,2,0,0,-4)]
theorem n9526 : R M9526 G := by
  apply branch u v required M9526 false P106
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[1,0,0,1,0,0]] (target:=M9508) (by rfl) n9508
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M9519) (by rfl) n9519
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,0,1,0]] (target:=M9525) (by rfl) n9525
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0] (by decide +kernel) (by rfl)
def M9561 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,2,0,2),(0,0,0,0,2,0,-2,2)]
theorem n9561 : R M9561 G := by
  apply branch u v required M9561 false P54
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,0,1,0]] (target:=M9549) (by rfl) n9549
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[1,0,0,-1,1,0]] (target:=M9560) (by rfl) n9560
def M9563 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n9563 : R M9563 G := by
  exact symmetry u v required M9563 M7174 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n7174
def M9620 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n9620 : R M9620 G := by
  apply branch u v required M9620 false P93
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,0,1,1,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,0,0,-1,0,0]] (target:=M9616) (by rfl) n9616
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[0,0,1,0,0,0,0],[-1,0,0,2,-1,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-2,0,0,2,-2,0,1]] (target:=M9619) (by rfl) n9619
def M9641 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2)]
theorem n9641 : R M9641 G := by
  apply branch u v required M9641 false P28
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,1]] (target:=M9640) (by rfl) n9640
def M9681 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9681 : R M9681 G := by
  apply branch u v required M9681 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9656) (by rfl) n9656
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9666) (by rfl) n9666
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M9675) (by rfl) n9675
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M9746 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n9746 : R M9746 G := by
  apply branch u v required M9746 false P58
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,-1],[0,0,0,1,0,0],[1,0,0,1,1,-1],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M9726) (by rfl) n9726
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[1,-1,0,0,1,0],[0,0,0,0,0,1]] (target:=M9738) (by rfl) n9738
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M9745) (by rfl) n9745
def M9782 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n9782 : R M9782 G := by
  apply branch u v required M9782 false P16
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M9780) (by rfl) n9780
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M9781) (by rfl) n9781
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
def M9801 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,0),(0,0,1,0,0,-2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,0,0,2)]
theorem n9801 : R M9801 G := by
  apply branch u v required M9801 false P29
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-2,0,0,1,-2,1,0],[0,0,0,0,1,0,0],[-1,0,0,0,-1,1,0],[-2,0,0,0,-2,1,0],[0,0,0,0,0,0,1]] (target:=M9799) (by rfl) n9799
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M9839 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,-4,4)]
theorem n9839 : R M9839 G := by
  apply branch u v required M9839 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M9813) (by rfl) n9813
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M9819) (by rfl) n9819
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,1],[0,0,1,0,0,0],[-1,1,0,1,-1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-1,1,0,0,-1,-1]] (target:=M9829) (by rfl) n9829
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1],[0,0,1,0,0,0],[-1,0,1,1,-1,-1],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-1,0,1,0,-1,-1]] (target:=M9838) (by rfl) n9838
  · exact castRows u v required _ [[1,1,0,-1,1,1],[1,0,1,-1,1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[-1,0,0,1,-1,-1]] (target:=M9813) (by rfl) n9813
#print axioms n8381
end Sun34.PaperC.Five
