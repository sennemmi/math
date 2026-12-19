import CGenF5Level7
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5110 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n5110 : R M5110 G := by
  apply branch u v required M5110 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M5106) (by rfl) n5106
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [6,1,0,5,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-3,1,0,-1,-3,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M5107) (by rfl) n5107
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,1],[0,0,0,0,0,0,1]] (target:=M5106) (by rfl) n5106
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [3,1,0,-4,3,-3,0] (by decide +kernel) (by rfl)
def M5214 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n5214 : R M5214 G := by
  apply branch u v required M5214 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5162) (by rfl) n5162
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,-1,0,1],[-1,1,-1,-1,1],[0,0,0,0,1]] (target:=M5164) (by rfl) n5164
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5188) (by rfl) n5188
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5203) (by rfl) n5203
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5213) (by rfl) n5213
def M5217 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n5217 : R M5217 G := by
  exact symmetry u v required M5217 M1822 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0],[0,1,0,0],[0,0,1,-1],[0,0,0,-1]] (by rfl) n1822
def M5219 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n5219 : R M5219 G := by
  exact symmetry u v required M5219 M2372 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,1,0,-1],[0,1,0,0,0],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2372
def M5393 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,0,4,-2,-2,0)]
theorem n5393 : R M5393 G := by
  apply branch u v required M5393 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M5371) (by rfl) n5371
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,-1],[0,0,0,0,1]] (target:=M5392) (by rfl) n5392
def M5516 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,-1,2,0,-2,0),(0,0,0,0,4,-2,-2,0)]
theorem n5516 : R M5516 G := by
  apply branch u v required M5516 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[-1,-1,0,1,0],[1,1,0,0,0],[2,2,0,0,-1]] (target:=M5459) (by rfl) n5459
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M5478) (by rfl) n5478
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[-1,1,0,-1,0],[0,0,0,0,1]] (target:=M5503) (by rfl) n5503
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,-1],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M5515) (by rfl) n5515
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M5543 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-4,2)]
theorem n5543 : R M5543 G := by
  apply branch u v required M5543 false P22
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M5529) (by rfl) n5529
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M5539) (by rfl) n5539
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M5542) (by rfl) n5542
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M5539) (by rfl) n5539
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1] (by decide +kernel) (by rfl)
def M5559 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,-2,-2)]
theorem n5559 : R M5559 G := by
  apply branch u v required M5559 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M5547) (by rfl) n5547
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-2,2,-1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-2,2,-2,0,0,1],[-3,3,-3,0,0,1]] (target:=M5554) (by rfl) n5554
  · exact castRows u v required _ [[-2,3,0,-2,0,-1],[-1,1,1,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-3,3,0,-3,0,-1]] (target:=M5557) (by rfl) n5557
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[2,0,1,-2,2,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[2,0,0,-2,2,1],[3,0,0,-3,3,1]] (target:=M5554) (by rfl) n5554
def M5566 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,-2,-4,8),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4)]
theorem n5566 : R M5566 G := by
  apply branch u v required M5566 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,-2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M3486) (by rfl) n3486
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,1]] (target:=M5564) (by rfl) n5564
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1],[-1,0,1,1,-1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,1]] (target:=M5565) (by rfl) n5565
def M5670 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,0,2)]
theorem n5670 : R M5670 G := by
  apply branch u v required M5670 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,1],[0,0,0,0,1],[-1,0,0,0,-1]] (target:=M5597) (by rfl) n5597
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M5623) (by rfl) n5623
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M5649) (by rfl) n5649
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,1],[1,0,0,0,1],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M5669) (by rfl) n5669
def M5715 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,-2,2,-2),(0,0,0,1,0,0,0,2)]
theorem n5715 : R M5715 G := by
  apply branch u v required M5715 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0],[2,0,-1,2,0],[2,0,-2,3,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M5687) (by rfl) n5687
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1],[2,0,1,-2,2],[2,0,0,-1,2],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M5714) (by rfl) n5714
def M5812 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,-4)]
theorem n5812 : R M5812 G := by
  apply branch u v required M5812 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,-1,0]] (target:=M5755) (by rfl) n5755
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[2,-2,1,2,0],[0,0,0,1,0],[2,-2,0,2,1],[3,-3,0,3,1]] (target:=M5770) (by rfl) n5770
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,-1],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[3,0,-3,3,2]] (target:=M5793) (by rfl) n5793
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5811) (by rfl) n5811
def M5840 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,-2,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,0)]
theorem n5840 : R M5840 G := by
  apply branch u v required M5840 false P19
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[0,0,0,0,1,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M5825) (by rfl) n5825
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M5825) (by rfl) n5825
  · exact castRows u v required _ [[-1,2,0,-1,0,0],[-2,2,1,-2,0,0],[-2,2,0,-1,0,0],[0,0,0,0,1,0],[-2,2,0,-2,0,1],[-3,3,0,-3,0,1]] (target:=M5826) (by rfl) n5826
  · exact castRows u v required _ [[-2,3,0,0,-2,-1],[-1,1,1,0,-1,-1],[-1,1,0,1,-1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-3,3,0,0,-3,-1]] (target:=M5838) (by rfl) n5838
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1] (by decide +kernel) (by rfl)
def M5896 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n5896 : R M5896 G := by
  exact symmetry u v required M5896 M5371 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n5371
def M5952 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n5952 : R M5952 G := by
  apply branch u v required M5952 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1],[0,0,1,0,0,0],[-1,0,1,1,-1,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-2,0,2,0,-2,1]] (target:=M5942) (by rfl) n5942
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[1,0,0,0,1,-1],[1,0,0,-1,2,-1],[1,0,0,-1,1,0],[2,0,0,-2,2,-1]] (target:=M5951) (by rfl) n5951
def M6022 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,-2,2,-2),(0,0,0,1,2,-2,0,2)]
theorem n6022 : R M6022 G := by
  apply branch u v required M6022 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M5968) (by rfl) n5968
  · exact castRows u v required _ [[-1,1,0,0,-1],[-2,0,1,0,-2],[-2,0,0,1,-2],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M5990) (by rfl) n5990
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,1,-1],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M5999) (by rfl) n5999
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1],[2,0,1,-2,2],[2,0,0,-1,2],[1,0,0,-1,2],[-1,0,0,1,-1]] (target:=M6021) (by rfl) n6021
def M6201 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,-2,2,2),(0,0,0,1,2,-2,0,2)]
theorem n6201 : R M6201 G := by
  apply branch u v required M6201 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1],[-2,0,1,0,-2],[0,0,0,1,0],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M6150) (by rfl) n6150
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[2,-2,1,2,0],[0,0,0,1,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M6170) (by rfl) n6170
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,1,-1],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M6200) (by rfl) n6200
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
def M6237 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,4,-2,-2,-2),(0,0,0,0,6,-2,-2,-2)]
theorem n6237 : R M6237 G := by
  apply branch u v required M6237 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-3,0,0,0,-3,2]] (target:=M6218) (by rfl) n6218
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[1,-1,1,0,1,-1],[0,0,0,1,0,0],[1,-1,0,0,2,-1],[1,-1,0,0,1,0],[3,-3,0,0,3,-1]] (target:=M6224) (by rfl) n6224
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M6225) (by rfl) n6225
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M6235) (by rfl) n6235
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
def M6310 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,-2,2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n6310 : R M6310 G := by
  exact symmetry u v required M6310 M5321 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n5321
def M6336 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,4,0),(0,0,0,0,4,0,-2,-2)]
theorem n6336 : R M6336 G := by
  apply branch u v required M6336 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M6323) (by rfl) n6323
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,1],[-1,0,0,0,0,0],[-2,0,0,-2,1,1],[-1,0,0,-1,0,1],[-2,0,0,-2,0,1]] (target:=M6324) (by rfl) n6324
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,-1],[1,0,0,-1,1,2],[1,0,0,-1,1,1]] (target:=M6335) (by rfl) n6335
def M6422 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,6,-2,-2,0),(0,0,0,1,8,-2,-2,-2)]
theorem n6422 : R M6422 G := by
  apply branch u v required M6422 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,0,1]] (target:=M6368) (by rfl) n6368
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,-1],[-1,1,0,0,0],[1,-1,0,0,1]] (target:=M6400) (by rfl) n6400
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,2,0,-1],[-1,0,1,1,-1],[-2,0,2,0,-1],[1,0,-1,0,1]] (target:=M6420) (by rfl) n6420
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1] (by decide +kernel) (by rfl)
def M6429 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,-2,0)]
theorem n6429 : R M6429 G := by
  apply branch u v required M6429 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M6425) (by rfl) n6425
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M6427) (by rfl) n6427
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[-1,0,0,2,-1,0],[-1,0,0,1,0,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M6428) (by rfl) n6428
def M6444 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-4,4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,4,-6,2)]
theorem n6444 : R M6444 G := by
  apply branch u v required M6444 false P20
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,0],[-1,1,0,1,-1,0,0],[-1,1,0,0,0,0,0],[-2,2,0,0,-2,1,1],[-1,1,0,0,-1,0,1],[-2,2,0,0,-2,0,1]] (target:=M6443) (by rfl) n6443
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M6458 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,-2,0),(0,0,0,0,0,2,0,-2)]
theorem n6458 : R M6458 G := by
  apply branch u v required M6458 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,-1],[2,-2,1,2,0,-2],[0,0,0,1,0,0],[2,-2,0,2,1,-2],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M6449) (by rfl) n6449
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M6457) (by rfl) n6457
  · exact castRows u v required _ [[1,1,-1,0,1,0],[2,0,-1,0,2,0],[0,0,0,1,0,0],[2,0,-2,0,3,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M6449) (by rfl) n6449
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M6496 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n6496 : R M6496 G := by
  exact symmetry u v required M6496 M5968 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n5968
def M6571 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,0,1,4,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n6571 : R M6571 G := by
  apply branch u v required M6571 false P102
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6565) (by rfl) n6565
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,-1],[-1,0,0,0,0,-1],[1,0,0,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6566) (by rfl) n6566
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M6674 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n6674 : R M6674 G := by
  apply branch u v required M6674 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[0,0,0,0,1,0],[-1,0,0,0,-1,1],[-1,0,0,0,-1,0]] (target:=M6666) (by rfl) n6666
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,1],[1,-1,0,1,0,0]] (target:=M6666) (by rfl) n6666
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,1,0,0],[1,0,-1,1,0,-1]] (target:=M6668) (by rfl) n6668
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1],[0,0,1,0,0,0],[-1,0,0,2,-1,-1],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[-2,0,0,2,-2,-1]] (target:=M6673) (by rfl) n6673
def M6703 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,4,-6,2,0)]
theorem n6703 : R M6703 G := by
  apply branch u v required M6703 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[2,0,2,0,0,1],[1,0,1,0,0,0]] (target:=M6677) (by rfl) n6677
  · exact castRows u v required _ [[1,1,0,1,0,-1],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[2,0,0,2,0,-1]] (target:=M6694) (by rfl) n6694
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M6697) (by rfl) n6697
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,0],[2,-2,0,2,0,1],[1,-1,0,1,0,0]] (target:=M6698) (by rfl) n6698
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[0,0,1,0,0,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M6702) (by rfl) n6702
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,1],[0,0,0,1,0,0],[1,0,0,-1,2,1],[-2,0,0,2,-2,-1],[-1,0,0,1,-1,-1]] (target:=M6677) (by rfl) n6677
def M6745 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-4,2,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,4,2,-2,0)]
theorem n6745 : R M6745 G := by
  apply branch u v required M6745 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-2,0,-1,0,0,1],[-2,0,-2,1,0,1],[-2,0,-2,0,1,1],[-1,0,-1,0,0,1],[-2,0,-2,0,0,1]] (target:=M6737) (by rfl) n6737
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-2,0,1,0,-2,1],[-2,0,0,1,-2,1],[-2,0,0,0,-1,1],[-1,0,0,0,-1,1],[-2,0,0,0,-2,1]] (target:=M6741) (by rfl) n6741
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-2,2,-1,0,0,-1],[-2,2,-2,1,0,-1],[-2,2,-2,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M6742) (by rfl) n6742
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0] (by decide +kernel) (by rfl)
def M6755 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-2,2),(0,0,0,0,0,2,0,0)]
theorem n6755 : R M6755 G := by
  apply branch u v required M6755 false P74
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-2,-2,1,0,0,0],[-2,-2,0,1,0,0],[-2,-2,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M6747) (by rfl) n6747
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,-1],[-1,0,-1,1,0,-1],[-1,0,-1,0,1,-1],[1,0,1,0,0,1],[0,0,0,0,0,1]] (target:=M6752) (by rfl) n6752
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1],[2,0,-1,2,0,-2],[2,0,-2,3,0,-2],[2,0,-2,2,1,-2],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M6747) (by rfl) n6747
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M6798 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0)]
theorem n6798 : R M6798 G := by
  apply branch u v required M6798 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M6772) (by rfl) n6772
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M6797) (by rfl) n6797
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M6820 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n6820 : R M6820 G := by
  apply branch u v required M6820 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,1],[1,-1,0,1,0,0]] (target:=M6803) (by rfl) n6803
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-1,0,1,0,-1,-1]] (target:=M6816) (by rfl) n6816
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[-1,0,0,1,-1,-1]] (target:=M6819) (by rfl) n6819
def M6879 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,4,-2,2,-2),(0,0,0,0,6,-4,2,-4)]
theorem n6879 : R M6879 G := by
  apply branch u v required M6879 false P20
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-2,2,-1,0,0,0],[0,0,0,1,0,0],[-2,2,-2,0,1,0],[-2,2,-2,0,0,1],[-3,3,-3,0,0,1]] (target:=M6865) (by rfl) n6865
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[-1,0,1,0,0,-1],[1,0,-1,1,1,1],[2,0,-2,2,0,3],[1,0,-1,1,0,1]] (target:=M6871) (by rfl) n6871
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[-1,0,1,1,-1,0],[1,0,-1,0,2,0],[2,0,-2,0,2,1],[1,0,-1,0,1,0]] (target:=M6877) (by rfl) n6877
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,1] (by decide +kernel) (by rfl)
def M6933 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,-2,0)]
theorem n6933 : R M6933 G := by
  apply branch u v required M6933 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M6927) (by rfl) n6927
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,0],[1,0,0,0,1,0],[1,0,0,-1,2,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M6932) (by rfl) n6932
def M7025 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,2,-2,2)]
theorem n7025 : R M7025 G := by
  apply branch u v required M7025 false P62
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0],[-2,0,1,-2,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M6988) (by rfl) n6988
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,1],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,0,1]] (target:=M7005) (by rfl) n7005
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,-1,1,1,0],[-1,1,0,0,0],[-1,1,0,-1,1],[1,-1,0,1,0]] (target:=M7023) (by rfl) n7023
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,-1,1,0]] (target:=M7005) (by rfl) n7005
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M7045 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,2,-4,4),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,-2,2,-4)]
theorem n7045 : R M7045 G := by
  apply branch u v required M7045 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[-2,0,0,1,-2,1],[-1,0,0,0,0,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M7043) (by rfl) n7043
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[1,-1,0,0,1,0]] (target:=M7044) (by rfl) n7044
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M7087 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7087 : R M7087 G := by
  apply branch u v required M7087 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,1],[-1,1,0,-1,1,1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M7084) (by rfl) n7084
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7086) (by rfl) n7086
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,-1,0] (by decide +kernel) (by rfl)
def M7175 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,2,-2)]
theorem n7175 : R M7175 G := by
  apply branch u v required M7175 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M7167) (by rfl) n7167
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M7168) (by rfl) n7168
  · exact castRows u v required _ [[1,1,-1,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M7174) (by rfl) n7174
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M7201 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n7201 : R M7201 G := by
  exact symmetry u v required M7201 M1585 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0],[0,1,0,0],[0,0,1,-1],[0,0,0,-1]] (by rfl) n1585
def M7240 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,4,-8),(0,0,0,0,0,4,2,-6)]
theorem n7240 : R M7240 G := by
  apply branch u v required M7240 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,0,1],[0,0,0,1,0,0,0],[-2,0,0,2,-1,0,1],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-2,0,0,2,-2,0,1]] (target:=M7239) (by rfl) n7239
def M7272 : List V := [(1,0,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n7272 : R M7272 G := by
  apply branch u v required M7272 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[0,0,1,0,0,0],[-2,-2,0,1,0,1],[-1,-1,0,0,1,0],[-1,-1,0,0,0,1],[-2,-2,0,0,0,1]] (target:=M7258) (by rfl) n7258
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7269) (by rfl) n7269
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7271) (by rfl) n7271
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M7334 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,6,-2),(0,0,0,0,2,-2,2,-2)]
theorem n7334 : R M7334 G := by
  apply branch u v required M7334 false P16
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M7333) (by rfl) n7333
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,-2,1,-2] (by decide +kernel) (by rfl)
def M7408 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,2,-2)]
theorem n7408 : R M7408 G := by
  apply branch u v required M7408 false P33
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M7358) (by rfl) n7358
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,1],[0,0,0,1,0],[-1,0,-1,0,1],[0,0,0,0,1]] (target:=M7380) (by rfl) n7380
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,1],[0,0,0,1,0],[-1,0,0,0,1],[0,0,0,0,1]] (target:=M7403) (by rfl) n7403
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
def M7450 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,-2,2,-2)]
theorem n7450 : R M7450 G := by
  apply branch u v required M7450 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[1,1,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M7433) (by rfl) n7433
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M7447) (by rfl) n7447
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M7449) (by rfl) n7449
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M7500 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7500 : R M7500 G := by
  apply branch u v required M7500 false P13
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7472) (by rfl) n7472
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,-1],[1,-1,1,1,-1],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M7498) (by rfl) n7498
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5597) (by rfl) n5597
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
def M7559 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0)]
theorem n7559 : R M7559 G := by
  apply branch u v required M7559 false P9
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0],[0,0,1,0,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M7304) (by rfl) n7304
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-2,2,1,-2,0],[-1,1,0,0,0],[-1,1,0,-1,1],[1,-1,0,1,0]] (target:=M7515) (by rfl) n7515
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M7542) (by rfl) n7542
  · exact castRows u v required _ [[-1,1,1,-1,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,0,1],[1,0,-1,1,0]] (target:=M7543) (by rfl) n7543
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M7558) (by rfl) n7558
def M7581 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n7581 : R M7581 G := by
  apply branch u v required M7581 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M7576) (by rfl) n7576
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M7578) (by rfl) n7578
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[1,0,0,-1,1,-1]] (target:=M7580) (by rfl) n7580
def M7604 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,-2,-2,0)]
theorem n7604 : R M7604 G := by
  apply branch u v required M7604 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M7592) (by rfl) n7592
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M7602) (by rfl) n7602
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M7592) (by rfl) n7592
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
#print axioms n5110
end Sun34.PaperC.Five
