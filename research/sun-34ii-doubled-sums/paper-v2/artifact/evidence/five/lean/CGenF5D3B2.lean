import CGenF5Level2
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M2507 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-4),(0,0,0,0,0,8,0,-4)]
theorem n2507 : R M2507 G := by
  apply branch u v required M2507 false P105
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,2,1,0,0,2,-2],[1,1,0,1,0,1,-1],[1,1,0,0,1,1,-1],[2,2,0,0,0,3,-2],[2,2,0,0,0,2,-1],[1,1,0,0,0,1,-1]] (target:=M2506) (by rfl) n2506
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,0,-1,0,2,0,0],[1,0,-1,1,1,0,0],[1,0,-1,0,2,0,0],[2,0,-2,0,2,1,0],[2,0,-2,0,2,0,1],[1,0,-1,0,1,0,0]] (target:=M2506) (by rfl) n2506
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M2514 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,8),(0,0,0,0,0,0,0,10)]
theorem n2514 : R M2514 G := by
  apply branch u v required M2514 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-8,0,0,-8,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,8,0,0,8,-4,-4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,0,1,1,0,0,0,-1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,0,-1,0,0,0,1],[0,0,0,0,0,0,0,0,1]] (target:=M2513) (by rfl) n2513
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,-4,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,0,2,0,0,1,-1,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,-1,0,0,-1,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M2513) (by rfl) n2513
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,0,-8,0,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,-1,16,-16,0,16,-16,8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-8,0,8,-8,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,8,-8,0,8,-8,4] (by decide +kernel) (by rfl)
def M2538 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2538 : R M2538 G := by
  apply branch u v required M2538 true P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,3,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,-36,0,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[-1,0,0,-2,0,0,0,0,1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M2535) (by rfl) n2535
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,0,6,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,-24,0,0,0,0,6,-15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,0,-12,0,-3,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,0,-24,0,-6,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,-24,0,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,-2,0,2,0,1,0,-1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M2537) (by rfl) n2537
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,-24,24,-6,6,0,-9] (by decide +kernel) (by rfl)
def M2542 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n2542 : R M2542 G := by
  apply branch u v required M2542 false P36
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,-2,2],[-5,5,1,0,-5,0,-3,3],[-1,1,0,1,-1,0,-1,0],[-2,2,0,0,-1,0,-1,1],[-3,3,0,0,-3,1,-2,2],[-3,3,0,0,-3,0,-1,2],[-4,4,0,0,-4,0,-2,3],[-6,6,0,0,-6,0,-3,4]] (target:=M1626) (by rfl) n1626
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
def M2601 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n2601 : R M2601 G := by
  exact symmetry u v required M2601 M2513 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,4,-3],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,2,-2],[0,0,1,0,0,0,3,-2],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,0,5,-3]] (by rfl) n2513
def M2636 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2636 : R M2636 G := by
  exact symmetry u v required M2636 M1426 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-1],[0,1,0,0,0,0,4,-1],[0,0,0,1,0,0,3,-1],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,3,-1],[0,0,0,0,0,1,3,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,5,-1]] (by rfl) n1426
def M2671 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2671 : R M2671 G := by
  exact symmetry u v required M2671 M1451 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-1],[0,1,0,0,0,0,4,-1],[0,0,0,1,0,0,2,-1],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,5,-1]] (by rfl) n1451
def M2751 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n2751 : R M2751 G := by
  apply branch u v required M2751 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,1,0,-1,0,1,0],[0,0,0,1,0,0,0,0,0],[1,0,0,1,1,-1,0,1,0],[1,0,0,1,0,0,0,1,0],[1,0,0,1,0,-1,1,1,0],[0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,1,0,-1,0]] (target:=M1702) (by rfl) n1702
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,1,1,0,-1,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[-1,1,0,0,-1,0,1,0,0],[0,0,0,0,0,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M1702) (by rfl) n1702
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2,-2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,4,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-4,-2] (by decide +kernel) (by rfl)
def M2777 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-4),(0,0,0,0,0,8,0,-4)]
theorem n2777 : R M2777 G := by
  apply branch u v required M2777 false P107
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,1,-1],[2,2,0,1,0,2,-2],[1,1,0,0,1,1,-1],[2,2,0,0,0,3,-2],[2,2,0,0,0,2,-1],[1,1,0,0,0,1,-1]] (target:=M2773) (by rfl) n2773
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,2,-1,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,0],[2,0,0,-1,2,0,0],[1,0,0,-1,2,0,0],[2,0,0,-2,2,1,0],[2,0,0,-2,2,0,1],[1,0,0,-1,1,0,0]] (target:=M2773) (by rfl) n2773
def M2781 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n2781 : R M2781 G := by
  exact symmetry u v required M2781 M1626 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-2],[0,1,0,0,0,0,4,-2],[0,0,0,1,0,0,1,-1],[0,0,1,0,0,0,2,-1],[0,0,0,0,1,0,2,-1],[0,0,0,0,0,1,2,-1],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,0,5,-2]] (by rfl) n1626
def M2805 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n2805 : R M2805 G := by
  apply branch u v required M2805 false P38
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,-2,2],[-1,1,1,0,-1,0,-1,0],[-5,5,0,1,-5,0,-3,3],[-2,2,0,0,-1,0,-1,1],[-3,3,0,0,-3,1,-2,2],[-3,3,0,0,-3,0,-1,2],[-4,4,0,0,-4,0,-2,3],[-6,6,0,0,-6,0,-3,4]] (target:=M1854) (by rfl) n1854
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M2841 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,8,0,-8),(0,0,0,0,0,0,2,-2)]
theorem n2841 : R M2841 G := by
  apply branch u v required M2841 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,-1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2839) (by rfl) n2839
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M2851 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2851 : R M2851 G := by
  apply branch u v required M2851 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,1,0],[0,0,0,0,0,1,0],[-1,0,1,0,-1,1,0],[0,0,0,0,0,0,1]] (target:=M2850) (by rfl) n2850
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M2878 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,8,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2878 : R M2878 G := by
  apply branch u v required M2878 false P26
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,0,0],[-1,1,1,0,-1,0,0,0],[0,0,0,1,0,0,0,0],[-3,3,0,0,-2,0,0,0],[-2,2,0,0,-2,1,0,0],[-3,3,0,0,-3,0,1,0],[-4,4,0,0,-4,0,1,1],[-4,4,0,0,-4,0,1,0]] (target:=M2877) (by rfl) n2877
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M2896 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2896 : R M2896 G := by
  apply branch u v required M2896 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[1,0,0,0,1,-1,0,1],[1,0,0,0,1,-1,0,0]] (target:=M2895) (by rfl) n2895
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M2919 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2919 : R M2919 G := by
  apply branch u v required M2919 false P38
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,1,-1],[0,0,0,0,0,0,1]] (target:=M2908) (by rfl) n2908
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M2918) (by rfl) n2918
def M2928 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2928 : R M2928 G := by
  exact symmetry u v required M2928 M2877 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-3,0,0,2],[-1,1,0,0,-2,0,0,1],[-1,0,1,0,-1,0,0,1],[-1,0,0,1,-4,0,0,2],[0,0,0,0,-3,0,0,1],[0,0,0,0,-4,1,0,1],[0,0,0,0,-5,0,1,1],[0,0,0,0,-5,0,0,2]] (by rfl) n2877
def M2939 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2939 : R M2939 G := by
  apply branch u v required M2939 false P51
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,-1,0,0,1,0,-1],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,0,0],[-1,1,-1,0,0,0,0,-1]] (target:=M2938) (by rfl) n2938
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,-3,0,0] (by decide +kernel) (by rfl)
def M2950 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2950 : R M2950 G := by
  exact symmetry u v required M2950 M2938 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-3,0,0,2],[-1,1,0,0,-4,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,0,0,1,-2,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-5,0,1,1],[0,0,0,0,-5,0,0,2]] (by rfl) n2938
def M2958 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2958 : R M2958 G := by
  apply branch u v required M2958 false P37
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,-1,0,1],[0,0,0,1,0,0,0,0],[1,1,0,0,1,-1,0,1],[1,1,0,0,0,0,0,1],[0,0,0,0,0,0,1,0],[1,1,0,0,0,-1,0,2],[1,1,0,0,0,-1,0,1]] (target:=M2938) (by rfl) n2938
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,2,0] (by decide +kernel) (by rfl)
def M2971 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2971 : R M2971 G := by
  exact symmetry u v required M2971 M2895 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-2,0,0,2],[-1,1,0,0,-3,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,0,0,1,-4,0,0,3],[0,0,0,0,-4,0,0,3],[0,0,0,0,-3,1,0,2],[0,0,0,0,-5,0,1,3],[0,0,0,0,-5,0,0,4]] (by rfl) n2895
def M2984 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2984 : R M2984 G := by
  apply branch u v required M2984 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M2980) (by rfl) n2980
  · exact castRows u v required _ [[1,1,1,0,0,-1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,1],[1,0,1,0,0,0,1],[2,0,2,0,0,-1,2],[0,0,0,0,0,0,1]] (target:=M2982) (by rfl) n2982
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,-1,0],[-1,1,0,-1,0,0,0],[-2,2,0,-2,0,-1,0],[0,0,0,0,0,0,1]] (target:=M2982) (by rfl) n2982
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,1],[-1,0,1,-1,0,1,1],[-1,0,1,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M2850) (by rfl) n2850
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M3010 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n3010 : R M3010 G := by
  apply branch u v required M3010 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M3001) (by rfl) n3001
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,1],[1,0,1,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M3005) (by rfl) n3005
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,0,1]] (target:=M3005) (by rfl) n3005
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,1],[-1,0,1,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M3009) (by rfl) n3009
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
def M3019 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n3019 : R M3019 G := by
  apply branch u v required M3019 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[3,-3,0,3,0,2,-1],[2,-2,0,2,0,1,0],[2,-2,0,2,0,1,-1]] (target:=M3009) (by rfl) n3009
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-3,0,3,0,-3,-1,-1],[-2,0,2,0,-2,-1,0],[-2,0,2,0,-2,-1,-1]] (target:=M3009) (by rfl) n3009
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,2,-2,-1,1],[-2,0,0,2,-2,-1,0]] (target:=M3018) (by rfl) n3018
def M3022 : List V := [(1,0,0,0,0,6,-2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,8,-4,-4)]
theorem n3022 : R M3022 G := by
  apply branch u v required M3022 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,-2,2,0,0,1,1],[1,-1,1,0,0,0,1],[2,-2,2,0,0,0,1]] (target:=M3009) (by rfl) n3009
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,0,2,-2,-1,1],[-1,0,0,1,-1,-1,1],[-2,0,0,2,-2,-2,1]] (target:=M3009) (by rfl) n3009
def M3043 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,0,4)]
theorem n3043 : R M3043 G := by
  apply branch u v required M3043 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,0,0,2,0,-1,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,1,1]] (target:=M3035) (by rfl) n3035
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M3057 : List V := [(1,0,0,0,0,6,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-2,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,8,-4,0)]
theorem n3057 : R M3057 G := by
  apply branch u v required M3057 false P36
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[2,0,0,2,0,-1,1],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M3056) (by rfl) n3056
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,1,0,1,0,0],[2,-2,2,0,0,1,1],[1,-1,1,0,0,0,1],[2,-2,2,0,0,0,1]] (target:=M3056) (by rfl) n3056
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3066 : List V := [(1,0,0,0,0,2,2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,-2,2,0),(0,0,0,0,0,0,4,0)]
theorem n3066 : R M3066 G := by
  apply branch u v required M3066 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,1],[1,0,1,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M3056) (by rfl) n3056
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0],[-1,0,1,0,-1,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,0],[0,0,0,0,0,0,1]] (target:=M3062) (by rfl) n3062
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,1],[-1,0,1,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M3062) (by rfl) n3062
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,-1,1,0,0]] (target:=M3065) (by rfl) n3065
def M3075 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n3075 : R M3075 G := by
  apply branch u v required M3075 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0,1]] (target:=M2850) (by rfl) n2850
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,0,1,0,0,0]] (target:=M2850) (by rfl) n2850
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M3107 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n3107 : R M3107 G := by
  apply branch u v required M3107 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,-2,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3104) (by rfl) n3104
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M3112 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n3112 : R M3112 G := by
  exact symmetry u v required M3112 M2839 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n2839
def M3125 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n3125 : R M3125 G := by
  exact symmetry u v required M3125 M848 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,0],[0,0,0,1,0,0,-1],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,0,-1],[0,0,0,0,0,1,-1]] (by rfl) n848
def M3153 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n3153 : R M3153 G := by
  exact symmetry u v required M3153 M821 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,4,-1],[0,0,0,1,0,0,3,-1],[0,1,0,0,0,0,2,-1],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,1,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,3,-1],[0,0,0,0,0,0,5,-1]] (by rfl) n821
def M3162 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3162 : R M3162 G := by
  exact symmetry u v required M3162 M853 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-4,4,0,0],[-1,0,0,1,-2,2,0,0],[-1,0,1,0,-3,3,0,0],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-2,1,0,0],[0,0,0,0,-2,1,0,1],[0,0,0,0,-3,2,0,0],[0,0,0,0,-5,5,-1,0]] (by rfl) n853
def M3187 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3187 : R M3187 G := by
  exact symmetry u v required M3187 M853 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-4,0,3,0],[-1,0,0,1,-2,0,1,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-3,1,1,0],[0,0,0,0,-5,0,3,0]] (by rfl) n853
def M3212 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-4,0)]
theorem n3212 : R M3212 G := by
  apply branch u v required M3212 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M3207) (by rfl) n3207
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[2,0,2,0,0,-1,0],[1,0,1,0,0,-1,1],[1,0,1,0,0,-1,0]] (target:=M3202) (by rfl) n3202
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[1,0,1,1,0,-1,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M3210) (by rfl) n3210
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[-2,2,-2,0,0,1,0],[-1,1,-1,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M3202) (by rfl) n3202
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,0,-1]] (target:=M3210) (by rfl) n3210
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M3238 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3238 : R M3238 G := by
  exact symmetry u v required M3238 M932 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-2,0,1,0],[-1,1,0,0,-4,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-2,1,0,0],[0,0,0,0,-5,0,2,0]] (by rfl) n932
def M3256 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3256 : R M3256 G := by
  exact symmetry u v required M3256 M2850 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n2850
def M3275 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,8,-8)]
theorem n3275 : R M3275 G := by
  exact symmetry u v required M3275 M3104 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,1,-1],[0,0,0,1,0,0,0],[0,1,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,2,-1]] (by rfl) n3104
def M3276 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3276 : R M3276 G := by
  exact symmetry u v required M3276 M3274 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n3274
def M3278 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3278 : R M3278 G := by
  apply branch u v required M3278 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3274) (by rfl) n3274
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2850) (by rfl) n2850
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M3297 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3297 : R M3297 G := by
  exact symmetry u v required M3297 M821 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-4,0,3,0],[-1,0,0,1,-3,0,2,0],[-1,1,0,0,-2,0,1,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-2,0,1,0],[0,0,0,0,-2,0,1,1],[0,0,0,0,-4,1,2,0],[0,0,0,0,-5,0,3,0]] (by rfl) n821
def M3325 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n3325 : R M3325 G := by
  exact symmetry u v required M3325 M2877 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-2,0,0,1],[-1,1,0,0,-1,0,0,1],[-1,0,0,1,-4,0,0,2],[0,0,0,0,-3,0,0,1],[0,0,0,0,-4,0,1,1],[0,0,0,0,-5,1,0,1],[0,0,0,0,-5,0,0,2]] (by rfl) n2877
def M3342 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3342 : R M3342 G := by
  exact symmetry u v required M3342 M932 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,1,0],[-1,0,0,1,-2,2,0,0],[-1,0,1,0,-4,4,1,0],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-3,2,1,0],[0,0,0,0,-3,2,1,1],[0,0,0,0,-2,1,1,0],[0,0,0,0,-5,5,1,0]] (by rfl) n932
def M3380 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n3380 : R M3380 G := by
  exact symmetry u v required M3380 M878 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,3,-2],[0,0,0,1,0,2,-2],[0,1,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,1,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,4,-3]] (by rfl) n878
def M3390 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,12,-2)]
theorem n3390 : R M3390 G := by
  apply branch u v required M3390 false P17
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,-3,0,0,-3,0],[-4,4,1,-4,0,0,-4,0],[-1,1,0,0,0,0,-1,0],[-2,2,0,-2,1,0,-2,0],[-3,3,0,-3,0,1,-3,0],[-2,2,0,-2,0,0,-1,0],[-5,5,0,-5,0,0,-5,1],[-6,6,0,-6,0,0,-6,1]] (target:=M2938) (by rfl) n2938
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,2,-2,0] (by decide +kernel) (by rfl)
def M3410 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n3410 : R M3410 G := by
  exact symmetry u v required M3410 M821 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-4,4,2,0],[-1,0,0,1,-3,3,1,0],[-1,0,1,0,-2,2,1,0],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-2,1,1,0],[0,0,0,0,-2,1,1,1],[0,0,0,0,-4,3,2,0],[0,0,0,0,-5,5,2,0]] (by rfl) n821
def M3431 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n3431 : R M3431 G := by
  exact symmetry u v required M3431 M3379 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n3379
#print axioms n2507
end Sun34.PaperC.Five
