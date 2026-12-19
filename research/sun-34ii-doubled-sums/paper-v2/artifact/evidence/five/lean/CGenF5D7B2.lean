import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5440 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,4,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-2,-2,0)]
theorem n5440 : R M5440 G := by
  apply branch u v required M5440 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[0,0,1,0,0,0],[1,0,1,1,0,-1],[0,0,0,0,1,0],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M5428) (by rfl) n5428
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[1,0,0,1,1,-1],[0,0,0,0,1,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M5437) (by rfl) n5437
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[1,-1,1,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M5438) (by rfl) n5438
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[0,0,1,0,0,0],[1,-1,0,1,1,0],[0,0,0,0,1,0],[1,-1,0,0,1,1],[2,-2,0,0,2,1]] (target:=M5428) (by rfl) n5428
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
def M5459 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,0),(0,0,1,-1,0,0,-2,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n5459 : R M5459 G := by
  apply branch u v required M5459 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,1,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5456) (by rfl) n5456
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M5524 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,-2,2)]
theorem n5524 : R M5524 G := by
  exact symmetry u v required M5524 M3350 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n3350
def M5542 : List V := [(1,0,0,0,0,4,4,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,4,-10)]
theorem n5542 : R M5542 G := by
  apply branch u v required M5542 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,-3,-1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,2,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,1,0,0,2,0],[2,-2,2,0,0,2,1],[3,-3,3,0,0,3,1]] (target:=M5541) (by rfl) n5541
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,0,-2] (by decide +kernel) (by rfl)
def M5547 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,-2,0)]
theorem n5547 : R M5547 G := by
  apply branch u v required M5547 false P20
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1],[-2,2,-1,0,0,0,-2],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,1,-2],[-3,3,-3,0,0,1,-2],[-3,3,-3,0,0,1,-3]] (target:=M5546) (by rfl) n5546
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,-1,0],[-1,1,1,0,-1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0],[-3,3,0,0,-3,-1,1],[-3,3,0,0,-3,-1,0]] (target:=M5541) (by rfl) n5541
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,0,2,-2,1,0],[-3,0,0,3,-3,1,1],[-3,0,0,3,-3,1,0]] (target:=M5546) (by rfl) n5546
def M5564 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,8,-10)]
theorem n5564 : R M5564 G := by
  apply branch u v required M5564 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,-2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,0,0],[1,0,0,0,1,0,1]] (target:=M4392) (by rfl) n4392
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,1]] (target:=M5541) (by rfl) n5541
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,-1,1] (by decide +kernel) (by rfl)
def M5597 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n5597 : R M5597 G := by
  apply branch u v required M5597 false P37
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M5580) (by rfl) n5580
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M5585) (by rfl) n5585
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,-1],[2,-2,1,0,2,-2],[1,-1,0,1,1,-1],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M5594) (by rfl) n5594
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M5580) (by rfl) n5580
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M5649 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,2,-4)]
theorem n5649 : R M5649 G := by
  apply branch u v required M5649 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[0,0,1,0,0,0],[1,0,1,1,0,-1],[0,0,0,0,1,0],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M5636) (by rfl) n5636
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[0,0,1,0,0,0],[1,0,0,1,1,-1],[0,0,0,0,1,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M5645) (by rfl) n5645
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-1,-2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,1],[-2,0,2,-2,0,1]] (target:=M5645) (by rfl) n5645
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M5687 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0)]
theorem n5687 : R M5687 G := by
  apply branch u v required M5687 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,1],[-1,0,-1,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,1]] (target:=M5683) (by rfl) n5683
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M5755 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n5755 : R M5755 G := by
  apply branch u v required M5755 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5731) (by rfl) n5731
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5740) (by rfl) n5740
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5753) (by rfl) n5753
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M5770 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n5770 : R M5770 G := by
  apply branch u v required M5770 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-2,0,-2,0,0,1]] (target:=M5285) (by rfl) n5285
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5757) (by rfl) n5757
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5768) (by rfl) n5768
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M5793 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-6,4)]
theorem n5793 : R M5793 G := by
  apply branch u v required M5793 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,1,1],[1,0,1,0,-1,0]] (target:=M5781) (by rfl) n5781
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5791) (by rfl) n5791
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M5825 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,4,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n5825 : R M5825 G := by
  apply branch u v required M5825 false P48
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,-1],[2,0,1,2,0,-2,-2],[2,0,0,3,0,-2,-2],[0,0,0,0,1,0,0],[2,0,0,2,0,-1,-2],[3,0,0,3,0,-2,-2],[3,0,0,3,0,-2,-3]] (target:=M5823) (by rfl) n5823
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M5860 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-4,2)]
theorem n5860 : R M5860 G := by
  exact symmetry u v required M5860 M1992 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,-1],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n1992
def M5884 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-4,-2)]
theorem n5884 : R M5884 G := by
  apply branch u v required M5884 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[-2,0,-2,0,0,1],[-1,0,-1,0,0,0]] (target:=M5193) (by rfl) n5193
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5875) (by rfl) n5875
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M5883) (by rfl) n5883
def M5904 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-4,0,0)]
theorem n5904 : R M5904 G := by
  exact symmetry u v required M5904 M4317 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n4317
def M5921 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-4,2,0)]
theorem n5921 : R M5921 G := by
  apply branch u v required M5921 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,2,0,0],[3,-3,1,3,0,0],[1,-1,0,2,0,0],[1,-1,0,1,1,0],[-2,2,0,-2,0,1],[-1,1,0,-1,0,0]] (target:=M5916) (by rfl) n5916
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0],[3,0,1,-3,3,0],[1,0,0,0,1,0],[1,0,0,-1,2,0],[-2,0,0,2,-2,1],[-1,0,0,1,-1,0]] (target:=M5920) (by rfl) n5920
def M5937 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-6,8,0),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,2,-4,0)]
theorem n5937 : R M5937 G := by
  apply branch u v required M5937 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M5924) (by rfl) n5924
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M5925) (by rfl) n5925
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1],[2,0,-1,0,2,2],[1,0,-1,1,1,1],[1,0,-1,0,2,1],[0,0,0,0,0,1],[1,0,-1,0,1,1]] (target:=M5925) (by rfl) n5925
  · exact castRows u v required _ [[1,1,0,-1,1,1],[3,0,1,-3,3,3],[2,0,0,-1,2,2],[2,0,0,-2,3,2],[-1,0,0,1,-1,0],[1,0,0,-1,1,1]] (target:=M5936) (by rfl) n5936
def M5942 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8)]
theorem n5942 : R M5942 G := by
  apply branch u v required M5942 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,0,1]] (target:=M5941) (by rfl) n5941
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,0] (by decide +kernel) (by rfl)
def M5968 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,0,-2)]
theorem n5968 : R M5968 G := by
  apply branch u v required M5968 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,0]] (target:=M5957) (by rfl) n5957
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M5958) (by rfl) n5958
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M5967) (by rfl) n5967
def M5990 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,6,2,-6),(0,0,0,1,0,2,0,0),(0,0,0,0,2,-4,0,2)]
theorem n5990 : R M5990 G := by
  apply branch u v required M5990 false P18
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,0],[-3,0,1,0,-3,0],[-3,0,0,1,-3,0],[-1,0,0,0,0,0],[2,0,0,0,2,1],[1,0,0,0,1,0]] (target:=M5977) (by rfl) n5977
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0],[3,0,1,-3,3,0],[3,0,0,-2,3,0],[1,0,0,-1,2,0],[-2,0,0,2,-2,1],[-1,0,0,1,-1,0]] (target:=M5989) (by rfl) n5989
def M5999 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,4,2,2,-6),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,4,0,-4)]
theorem n5999 : R M5999 G := by
  apply branch u v required M5999 false P21
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M5992) (by rfl) n5992
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[0,0,0,0,0,1]] (target:=M5997) (by rfl) n5997
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,-1],[1,0,-1,1,1,-1],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[0,0,0,0,0,1]] (target:=M5997) (by rfl) n5997
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[1,0,0,0,1,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M5992) (by rfl) n5992
def M6021 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,-6,0,8),(0,0,1,0,0,-6,2,6),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,2,0,-4)]
theorem n6021 : R M6021 G := by
  apply branch u v required M6021 false P109
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M6010) (by rfl) n6010
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,0],[4,0,-3,4,0,0],[3,0,-3,4,0,0],[3,0,-3,3,1,0],[-2,0,2,-2,0,1],[-1,0,1,-1,0,0]] (target:=M6020) (by rfl) n6020
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
def M6120 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,0,-4)]
theorem n6120 : R M6120 G := by
  apply branch u v required M6120 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0],[-2,0,1,-2,1],[-1,0,0,0,0],[-1,0,0,-1,1],[-2,0,0,-2,1]] (target:=M6037) (by rfl) n6037
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M6075) (by rfl) n6075
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[-2,0,2,-2,1]] (target:=M6077) (by rfl) n6077
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M6119) (by rfl) n6119
def M6150 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,-4,0,2)]
theorem n6150 : R M6150 G := by
  apply branch u v required M6150 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,0],[3,0,1,3,0,0],[-1,0,0,0,0,0],[1,0,0,1,1,0],[-2,0,0,-2,0,1],[-1,0,0,-1,0,0]] (target:=M6133) (by rfl) n6133
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,1],[-1,0,1,-1,0,0]] (target:=M6139) (by rfl) n6139
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,0,1,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,-1]] (target:=M6149) (by rfl) n6149
def M6235 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,4,-2,2,-2),(0,0,0,0,6,-2,2,-2),(0,0,0,0,0,0,4,0)]
theorem n6235 : R M6235 G := by
  apply branch u v required M6235 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,2,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,1],[-2,0,1,2,-2,0,2],[0,0,0,1,0,0,0],[-2,0,0,2,-1,0,2],[-2,0,0,2,-2,1,2],[-3,0,0,3,-3,1,3],[0,0,0,0,0,0,1]] (target:=M6234) (by rfl) n6234
def M6276 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,0),(0,0,0,0,6,-2,-2,-2)]
theorem n6276 : R M6276 G := by
  apply branch u v required M6276 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[1,0,1,1,0,-1],[0,0,0,1,0,0],[2,0,0,2,1,-1],[1,0,0,1,0,0],[3,0,0,3,0,-1]] (target:=M6251) (by rfl) n6251
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[-1,0,2,0,-1,-1],[0,0,0,1,0,0],[-2,0,2,0,-1,-1],[-1,0,1,0,-1,0],[-3,0,3,0,-3,-1]] (target:=M6263) (by rfl) n6263
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-2,0,1,2,-2,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-2,0,0,2,-2,1],[-3,0,0,3,-3,1]] (target:=M6275) (by rfl) n6275
def M6305 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,4,-2,-2,0),(0,0,0,0,6,-2,-2,-2)]
theorem n6305 : R M6305 G := by
  apply branch u v required M6305 false P84
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-2,-2,1,0,0,0],[0,0,0,1,0,0],[-2,-2,0,0,1,0],[-2,-2,0,0,0,1],[-3,-3,0,0,0,1]] (target:=M6287) (by rfl) n6287
  · exact castRows u v required _ [[1,1,1,0,0,-1],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-3,0,-3,0,0,2]] (target:=M6296) (by rfl) n6296
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M6303) (by rfl) n6303
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M6312 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,-2)]
theorem n6312 : R M6312 G := by
  exact symmetry u v required M6312 M5503 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n5503
def M6320 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,0,-2,-2)]
theorem n6320 : R M6320 G := by
  apply branch u v required M6320 false P15
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M6315) (by rfl) n6315
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[-2,2,-1,0,0,-1],[-1,1,-1,1,0,-1],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M6319) (by rfl) n6319
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[-2,2,1,0,-2,-1],[-1,1,0,1,-1,-1],[-1,1,0,0,0,-1],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M5757) (by rfl) n5757
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M6321 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,2,-2,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n6321 : R M6321 G := by
  exact symmetry u v required M6321 M6075 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,2],[0,0,1,0,1],[0,0,0,1,-2],[0,0,0,0,-1]] (by rfl) n6075
def M6324 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,6,-6),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6)]
theorem n6324 : R M6324 G := by
  exact symmetry u v required M6324 M5768 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5768
def M6400 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,-2,0,2),(0,0,0,1,2,-2,0,0),(0,0,0,0,6,0,-2,-2)]
theorem n6400 : R M6400 G := by
  apply branch u v required M6400 false P23
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M6380) (by rfl) n6380
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-2,2,-1,0,0,0],[-3,3,-3,1,0,1],[-1,1,-1,0,1,0],[-2,2,-2,0,0,1],[-3,3,-3,0,0,1]] (target:=M6387) (by rfl) n6387
  · exact castRows u v required _ [[-2,3,0,-2,0,-1],[-1,1,1,-1,0,-1],[-3,3,0,-2,0,-1],[-2,2,0,-2,1,-1],[-1,1,0,-1,0,0],[-3,3,0,-3,0,-1]] (target:=M6398) (by rfl) n6398
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M6420 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,2),(0,0,1,0,2,-2,-2,2),(0,0,0,1,0,-2,-2,2),(0,0,0,0,4,0,0,-2)]
theorem n6420 : R M6420 G := by
  apply branch u v required M6420 false P23
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,1],[-1,0,0,0,0,0],[-2,0,0,-2,1,1],[-1,0,0,-1,0,1],[-2,0,0,-2,0,1]] (target:=M6409) (by rfl) n6409
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,0]] (target:=M6418) (by rfl) n6418
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,-1] (by decide +kernel) (by rfl)
def M6428 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,2,-4)]
theorem n6428 : R M6428 G := by
  exact symmetry u v required M6428 M2190 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,-1],[0,0,1,0,0,-4],[0,1,0,0,0,-3],[0,0,0,1,0,-2],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n2190
def M6443 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n6443 : R M6443 G := by
  exact symmetry u v required M6443 M2587 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,4,-1],[0,0,1,0,0,1,-1],[0,1,0,0,0,2,-1],[0,0,0,1,0,3,-1],[0,0,0,0,1,1,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,5,-1]] (by rfl) n2587
def M6449 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-6,8),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n6449 : R M6449 G := by
  exact symmetry u v required M6449 M5977 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n5977
def M6457 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-4,6),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2)]
theorem n6457 : R M6457 G := by
  apply branch u v required M6457 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,1,0],[0,0,0,1,0,0,0],[-2,0,0,2,-1,1,0],[-1,0,0,1,-1,1,0],[0,0,0,0,0,0,1],[-2,0,0,2,-2,1,0]] (target:=M6456) (by rfl) n6456
def M6493 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,4,-6,-2,4)]
theorem n6493 : R M6493 G := by
  apply branch u v required M6493 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,0],[2,0,2,0,0,1],[1,0,1,0,0,0]] (target:=M6474) (by rfl) n6474
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M6483) (by rfl) n6483
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M6492) (by rfl) n6492
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
def M6559 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-6,0),(0,0,0,1,0,0,-8,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n6559 : R M6559 G := by
  apply branch u v required M6559 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,-1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6541) (by rfl) n6541
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6553) (by rfl) n6553
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6558) (by rfl) n6558
def M6565 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,0,0,0,-2),(0,0,0,1,4,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n6565 : R M6565 G := by
  exact symmetry u v required M6565 M2314 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,0,1],[-1,1,0,0,0,-1],[-1,0,1,0,0,2],[-1,0,0,1,0,-2],[0,0,0,0,0,-1],[0,0,0,0,1,-1]] (by rfl) n2314
def M6645 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n6645 : R M6645 G := by
  apply branch u v required M6645 false P54
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,-1],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M6626) (by rfl) n6626
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6635) (by rfl) n6635
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M6644) (by rfl) n6644
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6668 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,2,-4,-2),(0,0,0,0,0,4,-2,-2)]
theorem n6668 : R M6668 G := by
  apply branch u v required M6668 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,1],[0,0,1,0,0,0,0],[-3,0,3,1,-3,-2,2],[0,0,0,0,1,0,0],[-3,0,3,0,-3,-1,2],[-2,0,2,0,-2,-1,2],[-4,0,4,0,-4,-2,3]] (target:=M6667) (by rfl) n6667
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M6694 : List V := [(1,0,0,0,0,8,-6,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,10,-10,0)]
theorem n6694 : R M6694 G := by
  apply branch u v required M6694 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,-3,-1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,3,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1],[-2,0,3,0,-2,-2,0],[0,0,0,1,0,0,0],[-2,0,2,0,-1,-2,0],[-1,0,1,0,-1,0,0],[-4,0,4,0,-4,-4,1],[-5,0,5,0,-5,-5,1]] (target:=M6686) (by rfl) n6686
  · exact castRows u v required _ [[-3,1,0,3,-3,-3,1],[-4,0,1,4,-4,-4,2],[0,0,0,1,0,0,0],[-4,0,0,4,-3,-4,2],[-2,0,0,2,-2,-1,1],[-3,0,0,3,-3,-3,2],[-5,0,0,5,-5,-5,3]] (target:=M6693) (by rfl) n6693
def M6724 : List V := [(1,0,0,0,0,-2,2,0),(0,1,0,0,0,-6,4,0),(0,0,1,0,0,-4,2,0),(0,0,0,1,0,-6,2,2),(0,0,0,0,2,2,-2,0)]
theorem n6724 : R M6724 G := by
  apply branch u v required M6724 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1],[-1,0,0,0,0,1],[-1,0,-1,1,0,1],[-1,0,-1,0,1,1],[0,0,0,0,0,1],[-1,0,-1,0,0,1]] (target:=M6714) (by rfl) n6714
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1],[-1,0,1,0,-1,1],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[0,0,0,0,0,1],[-1,0,0,0,-1,1]] (target:=M6721) (by rfl) n6721
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0] (by decide +kernel) (by rfl)
def M6741 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,8,-2,0),(0,0,0,1,0,6,-2,2),(0,0,0,0,2,6,-2,0),(0,0,0,0,0,10,-2,0)]
theorem n6741 : R M6741 G := by
  apply branch u v required M6741 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,1,-1],[1,1,0,0,1,1,-1],[1,1,0,0,0,2,-1],[1,1,0,0,0,1,0],[1,1,0,0,0,1,-1]] (target:=M6738) (by rfl) n6738
  · exact castRows u v required _ [[4,1,4,0,0,0,-2],[1,0,2,0,0,0,-1],[3,0,3,1,0,0,-2],[1,0,1,0,1,0,-1],[1,0,1,0,0,1,-1],[3,0,3,0,0,0,-1],[5,0,5,0,0,0,-2]] (target:=M6739) (by rfl) n6739
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
def M6742 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,8,-6,0),(0,0,0,1,0,6,-6,2),(0,0,0,0,2,6,-4,0),(0,0,0,0,0,10,-6,0)]
theorem n6742 : R M6742 G := by
  exact symmetry u v required M6742 M6010 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,-1],[0,0,1,0,0,-1],[0,0,0,1,0,-1],[0,1,0,0,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n6010
def M6747 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,-6,0),(0,0,0,1,0,0,-6,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0)]
theorem n6747 : R M6747 G := by
  exact symmetry u v required M6747 M6020 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n6020
#print axioms n5440
end Sun34.PaperC.Five
