import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M2428 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,6,0,-2),(0,0,0,0,0,0,2,2)]
theorem n2428 : R M2428 G := by
  apply branch u v required M2428 false P100
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,1,-1,0],[3,0,1,3,0,3,-2,0],[0,0,0,1,0,0,0,0],[2,0,0,2,1,2,-2,0],[2,0,0,2,0,3,-2,0],[2,0,0,2,0,2,-1,0],[0,0,0,0,0,0,0,1],[3,0,0,3,0,3,-2,0]] (target:=M2427) (by rfl) n2427
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M2439 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-6)]
theorem n2439 : R M2439 G := by
  apply branch u v required M2439 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,-3,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,2,-2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0,0],[-3,0,1,3,-3,0,1,-1],[0,0,0,1,0,0,0,0],[-2,0,0,2,-1,0,1,-1],[-3,0,0,3,-3,1,1,-1],[-3,0,0,3,-3,0,2,-1],[-2,0,0,2,-2,0,1,0],[-4,0,0,4,-4,0,2,-1]] (target:=M2427) (by rfl) n2427
def M2444 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n2444 : R M2444 G := by
  exact symmetry u v required M2444 M1807 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0]] (by rfl) n1807
def M2454 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n2454 : R M2454 G := by
  exact symmetry u v required M2454 M1807 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-4,0,0,2],[-1,1,0,0,-1,0,0,1],[-1,0,0,1,-2,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,0,2]] (by rfl) n1807
def M2468 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n2468 : R M2468 G := by
  exact symmetry u v required M2468 M1807 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-4,0,2,0],[-1,1,0,0,-1,0,1,0],[-1,0,1,0,-2,0,1,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,2,0]] (by rfl) n1807
def M2482 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-10)]
theorem n2482 : R M2482 G := by
  apply branch u v required M2482 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,0,-1],[0,0,0,1,0,0,0,0],[1,1,0,0,1,1,0,-1],[1,1,0,0,0,2,0,-1],[1,1,0,0,0,1,1,-1],[1,1,0,0,0,1,0,0],[1,1,0,0,0,1,0,-1]] (target:=M1807) (by rfl) n1807
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-2,0] (by decide +kernel) (by rfl)
def M2491 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n2491 : R M2491 G := by
  apply branch u v required M2491 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,-1],[0,0,1,0,0,0,0,0],[3,0,0,4,0,-3,0,-1],[4,0,0,4,1,-4,0,-1],[4,0,0,4,0,-3,0,-1],[4,0,0,4,0,-4,1,-1],[1,0,0,1,0,-1,0,0],[5,0,0,5,0,-5,0,-1]] (target:=M2488) (by rfl) n2488
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,-7,7,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,0,4,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,0,8,0,8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M2517 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,0,10)]
theorem n2517 : R M2517 G := by
  apply branch u v required M2517 false P13
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-8,0,0,-8,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]] (target:=M2514) (by rfl) n2514
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,8,0,-8,8,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
def M2540 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,12,-2)]
theorem n2540 : R M2540 G := by
  apply branch u v required M2540 false P36
  apply ten
  · exact castRows u v required _ [[3,4,0,0,0,-3,0,0],[1,1,1,0,0,-1,0,0],[2,2,0,1,0,-2,0,0],[4,4,0,0,1,-4,0,0],[3,3,0,0,0,-2,0,0],[3,3,0,0,0,-3,1,0],[5,5,0,0,0,-5,0,1],[6,6,0,0,0,-6,0,1]] (target:=M2538) (by rfl) n2538
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,3,0] (by decide +kernel) (by rfl)
def M2562 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n2562 : R M2562 G := by
  exact symmetry u v required M2562 M1569 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0]] (by rfl) n1569
def M2565 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,2,2,0),(0,0,0,0,0,4,2,0),(0,0,0,0,0,0,4,2)]
theorem n2565 : R M2565 G := by
  apply branch u v required M2565 false P47
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,0,3,0,1,-2],[2,-2,1,0,2,0,1,-2],[1,-1,0,1,1,0,0,-1],[2,-2,0,0,3,0,1,-2],[1,-1,0,0,1,1,0,-1],[1,-1,0,0,1,0,1,-1],[2,-2,0,0,2,0,1,-1],[4,-4,0,0,4,0,2,-3]] (target:=M1778) (by rfl) n1778
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M2592 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2592 : R M2592 G := by
  exact symmetry u v required M2592 M1945 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,2,-2],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,3,-3],[0,0,1,0,0,0,4,-4],[0,0,0,0,1,0,3,-3],[0,0,0,0,0,1,3,-3],[0,0,0,0,0,0,4,-3],[0,0,0,0,0,0,5,-4]] (by rfl) n1945
def M2602 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n2602 : R M2602 G := by
  apply branch u v required M2602 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,-9,0,9,0,0,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,0,1,-1,0,1,-1],[0,0,0,1,0,0,0,0,0],[1,0,0,0,2,-1,0,1,-1],[1,0,0,0,1,0,0,1,-1],[1,0,0,0,1,-1,1,1,-1],[0,0,0,0,0,0,0,1,0],[-1,0,0,0,-1,1,0,-1,1]] (target:=M2601) (by rfl) n2601
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,9,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2,-2] (by decide +kernel) (by rfl)
def M2619 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2619 : R M2619 G := by
  exact symmetry u v required M2619 M2538 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-3],[0,1,0,0,0,0,1,-1],[0,0,0,1,0,0,2,-2],[0,0,1,0,0,0,4,-4],[0,0,0,0,1,0,2,-2],[0,0,0,0,0,1,2,-2],[0,0,0,0,0,0,4,-3],[0,0,0,0,0,0,5,-4]] (by rfl) n2538
def M2637 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-6)]
theorem n2637 : R M2637 G := by
  apply branch u v required M2637 false P37
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,1,-1],[0,0,1,0,0,0,0,0],[1,-1,0,1,1,0,1,-1],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,1,-1],[1,-1,0,0,1,0,2,-1],[1,-1,0,0,1,0,1,0],[2,-2,0,0,2,0,2,-1]] (target:=M2636) (by rfl) n2636
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M2642 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,2,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n2642 : R M2642 G := by
  apply branch u v required M2642 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1,0],[-1,1,1,0,-1,0,-1,0],[-1,1,0,1,-1,0,-1,0],[-2,2,0,0,-1,0,-1,0],[-1,1,0,0,-1,1,-1,0],[-1,1,0,0,-1,0,0,0],[0,0,0,0,0,0,0,1],[-2,2,0,0,-2,0,-1,0]] (target:=M1750) (by rfl) n1750
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M2672 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,6,0,-2),(0,0,0,0,0,0,2,2)]
theorem n2672 : R M2672 G := by
  apply branch u v required M2672 false P97
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,-1,0],[0,0,1,0,0,0,0,0],[3,0,3,1,0,3,-2,0],[2,0,2,0,1,2,-2,0],[2,0,2,0,0,3,-2,0],[2,0,2,0,0,2,-1,0],[0,0,0,0,0,0,0,1],[3,0,3,0,0,3,-2,0]] (target:=M2671) (by rfl) n2671
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M2705 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-6)]
theorem n2705 : R M2705 G := by
  apply branch u v required M2705 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0,0],[-3,0,3,1,-3,3,-2,-1],[-2,0,2,0,-1,2,-1,-1],[-3,0,3,0,-3,4,-2,-1],[-3,0,3,0,-3,3,-1,-1],[-2,0,2,0,-2,2,-1,0],[-4,0,4,0,-4,4,-2,-1]] (target:=M2671) (by rfl) n2671
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
def M2710 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n2710 : R M2710 G := by
  exact symmetry u v required M2710 M1750 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0]] (by rfl) n1750
def M2722 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n2722 : R M2722 G := by
  exact symmetry u v required M2722 M1569 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,1,0,0,-4,0,0,2],[-1,0,0,1,-2,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,0,2]] (by rfl) n1569
def M2733 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n2733 : R M2733 G := by
  exact symmetry u v required M2733 M1163 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-4,0,2,0],[-1,1,0,0,-2,0,1,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,2,0]] (by rfl) n1163
def M2746 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-10)]
theorem n2746 : R M2746 G := by
  apply branch u v required M2746 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,1,0,1,0,1,0,-1],[1,1,0,0,1,1,0,-1],[1,1,0,0,0,2,0,-1],[1,1,0,0,0,1,1,-1],[1,1,0,0,0,1,0,0],[1,1,0,0,0,1,0,-1]] (target:=M1569) (by rfl) n1569
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M2755 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n2755 : R M2755 G := by
  apply branch u v required M2755 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,-1],[3,0,4,0,0,-3,0,-1],[0,0,0,1,0,0,0,0],[4,0,4,0,1,-4,0,-1],[4,0,4,0,0,-3,0,-1],[4,0,4,0,0,-4,1,-1],[1,0,1,0,0,-1,0,0],[5,0,5,0,0,-5,0,-1]] (target:=M2751) (by rfl) n2751
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,4,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,4,-2] (by decide +kernel) (by rfl)
def M2782 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,2,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,8),(0,0,0,0,0,0,0,10)]
theorem n2782 : R M2782 G := by
  apply branch u v required M2782 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,8,0,0,8,0,-4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-8,0,0,-8,0,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,1,0,1,0,0,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,0,-1,0,0,0,1],[0,0,0,0,0,0,0,0,1]] (target:=M2781) (by rfl) n2781
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,-1,2,0,0,1,0,-1,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,-1,0,0,-1,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M2781) (by rfl) n2781
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,0,-8,0,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-1,-16,16,0,-16,16,8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,8,0,-8,8,0,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-8,8,0,-8,4,-4] (by decide +kernel) (by rfl)
def M2790 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,8,0,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,8,0,0),(0,0,0,0,0,10,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n2790 : R M2790 G := by
  exact symmetry u v required M2790 M397 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-1,1,0,1],[-1,0,1,0,-2,1,0,2],[-1,0,0,1,-3,2,0,3],[-1,1,0,0,-4,3,0,4],[0,0,0,0,-5,4,0,4],[0,0,0,0,-5,4,1,4],[0,0,0,0,-5,4,0,5],[0,0,0,0,-1,1,0,0]] (by rfl) n397
def M2800 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2800 : R M2800 G := by
  exact symmetry u v required M2800 M1446 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-3],[0,1,0,0,0,0,2,-2],[0,0,0,1,0,0,4,-4],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,2,-2],[0,0,0,0,0,1,2,-2],[0,0,0,0,0,0,4,-3],[0,0,0,0,0,0,5,-4]] (by rfl) n1446
def M2854 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2854 : R M2854 G := by
  apply branch u v required M2854 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,1,0,1,1],[2,-2,2,0,1,2],[0,0,0,0,0,1]] (target:=M2841) (by rfl) n2841
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2851) (by rfl) n2851
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
def M2883 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n2883 : R M2883 G := by
  apply branch u v required M2883 false P33
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,-1,1,0,1,0,1],[1,-1,1,0,0,1,1],[2,-2,2,0,0,1,2],[0,0,0,0,0,0,1]] (target:=M2878) (by rfl) n2878
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M2882) (by rfl) n2882
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M2897 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-4),(0,0,0,0,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2897 : R M2897 G := by
  apply branch u v required M2897 false P73
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,1,-1],[0,0,0,0,0,1,0],[1,0,1,0,0,1,0],[1,0,1,0,0,1,-1]] (target:=M2889) (by rfl) n2889
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0],[-1,0,2,0,-1,1,0],[0,0,0,1,0,0,0],[-2,0,2,0,-1,2,0],[1,0,-1,0,1,0,0],[1,0,-1,0,1,-1,0],[0,0,0,0,0,0,1]] (target:=M2896) (by rfl) n2896
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M2929 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2929 : R M2929 G := by
  apply branch u v required M2929 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,-1],[1,-1,1,0,0,0,0,0],[1,-1,1,0,0,0,0,-1]] (target:=M2928) (by rfl) n2928
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M2940 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2940 : R M2940 G := by
  apply branch u v required M2940 false P61
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1]] (target:=M2934) (by rfl) n2934
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[1,0,0,0,1,1,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,-1,0],[1,0,-1,0,1,2,0],[-1,0,1,0,-1,-1,0],[0,0,0,0,0,0,1]] (target:=M2939) (by rfl) n2939
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0] (by decide +kernel) (by rfl)
def M2951 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,18),(0,0,0,0,0,0,0,20)]
theorem n2951 : R M2951 G := by
  apply branch u v required M2951 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,1,-2],[1,0,2,0,0,-1,0,1,-2],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,0,1,0,0,-1,0,2,-2],[-1,0,-1,0,0,1,0,-1,2]] (target:=M2950) (by rfl) n2950
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,0,-27,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,27,0,0,0,0,27,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,1,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,1,1,0],[-1,1,0,-1,0,0,-1,0,0]] (target:=M2950) (by rfl) n2950
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M2961 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2961 : R M2961 G := by
  apply branch u v required M2961 false P78
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,1],[0,0,0,1,0,0,0],[-2,0,-2,0,1,0,2],[-1,0,-1,0,0,1,1],[1,0,1,0,0,0,-1],[0,0,0,0,0,0,1]] (target:=M2958) (by rfl) n2958
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M2973 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2973 : R M2973 G := by
  apply branch u v required M2973 false P30
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[-1,-1,1,0,0,1,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,-1,0,0,0,1,-1,1],[-1,-1,0,0,0,1,-1,0]] (target:=M2971) (by rfl) n2971
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M3023 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4)]
theorem n3023 : R M3023 G := by
  exact symmetry u v required M3023 M3019 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3019
def M3045 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0)]
theorem n3045 : R M3045 G := by
  apply branch u v required M3045 false P43
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,-1,0,0,0,1,0]] (target:=M3035) (by rfl) n3035
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,-1,0]] (target:=M3035) (by rfl) n3035
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,0]] (target:=M3043) (by rfl) n3043
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M3076 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,-4,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n3076 : R M3076 G := by
  apply branch u v required M3076 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,-1,2,0,0,1],[-2,0,2,-2,1,0,-2],[-2,0,2,-2,0,1,-2],[-2,0,2,-2,0,0,-1],[-1,0,1,-1,0,0,-1]] (target:=M2850) (by rfl) n2850
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M3075) (by rfl) n3075
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,-1],[-2,0,0,2,-1,0,2],[-2,0,0,2,-2,1,2],[-2,0,0,2,-2,0,3],[-1,0,0,1,-1,0,1]] (target:=M2850) (by rfl) n2850
def M3109 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n3109 : R M3109 G := by
  exact symmetry u v required M3109 M879 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,3,-2],[0,1,0,0,1,-1],[0,0,1,0,0,0],[0,0,0,1,1,-1],[0,0,0,0,1,-1],[0,0,0,0,4,-3]] (by rfl) n879
def M3116 : List V := [(1,0,0,0,0,6,-4,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,8,-8,0)]
theorem n3116 : R M3116 G := by
  apply branch u v required M3116 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[3,0,3,0,0,1,-1],[1,0,1,0,0,0,0],[4,0,4,0,0,0,-1]] (target:=M3112) (by rfl) n3112
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[1,-1,0,0,2,0,-1],[3,-3,0,0,3,1,-1],[1,-1,0,0,1,0,0],[4,-4,0,0,4,0,-1]] (target:=M3112) (by rfl) n3112
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M3122 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,6,-6),(0,0,0,0,2,2,4,-8),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,8,-8)]
theorem n3122 : R M3122 G := by
  apply branch u v required M3122 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1,0],[1,0,2,0,0,0,-1,0],[0,0,0,1,0,0,0,0],[1,0,1,0,1,0,-1,0],[1,0,1,0,0,1,-1,0],[-1,0,-1,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M3112) (by rfl) n3112
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0,0],[-1,1,1,0,-1,0,0,0],[0,0,0,1,0,0,0,0],[-1,1,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0],[1,-1,0,0,1,0,0,0],[0,0,0,0,0,0,0,1]] (target:=M3112) (by rfl) n3112
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,-2,0,0] (by decide +kernel) (by rfl)
def M3129 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n3129 : R M3129 G := by
  apply branch u v required M3129 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,1,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M3125) (by rfl) n3125
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M3154 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,4,-4),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-4)]
theorem n3154 : R M3154 G := by
  apply branch u v required M3154 false P13
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,2,-1,0,2,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-3,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1,-1],[3,-3,4,0,0,3,-2,-2],[4,-4,4,1,0,4,-2,-3],[2,-2,2,0,1,2,-1,-2],[5,-5,5,0,0,6,-3,-4],[3,-3,3,0,0,3,-1,-2],[2,-2,2,0,0,2,-1,-1],[6,-6,6,0,0,6,-3,-4]] (target:=M3153) (by rfl) n3153
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M3164 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n3164 : R M3164 G := by
  apply branch u v required M3164 false P35
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,-1,0,0,1,1,-1,1],[0,0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0,1],[-1,-1,0,0,0,1,-1,2],[-1,-1,0,0,0,1,-1,1]] (target:=M3162) (by rfl) n3162
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M3172 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,0,-4)]
theorem n3172 : R M3172 G := by
  exact symmetry u v required M3172 M3010 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3010
def M3173 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-8)]
theorem n3173 : R M3173 G := by
  exact symmetry u v required M3173 M3107 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1,-1],[0,0,1,0,0,0],[0,1,0,0,1,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,2,-1]] (by rfl) n3107
def M3188 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n3188 : R M3188 G := by
  apply branch u v required M3188 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-1,21,0,0,-21,21,-12,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,27,0,-27,0,6,24] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,0,9,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-3,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,1,1,0,-1,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M3187) (by rfl) n3187
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-1,-1] (by decide +kernel) (by rfl)
def M3221 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,-2)]
theorem n3221 : R M3221 G := by
  apply branch u v required M3221 false P48
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,1,0],[-1,0,0,0,0,-1,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,-1,0,0,-1,1,1],[-1,0,-1,0,0,-1,1,0]] (target:=M2950) (by rfl) n2950
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M3225 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n3225 : R M3225 G := by
  apply branch u v required M3225 false P51
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,1,0,1,0,-1,1],[0,0,0,0,0,1,0,0],[1,0,1,0,0,0,0,1],[1,0,1,0,0,0,-1,2],[1,0,1,0,0,0,-1,1]] (target:=M2928) (by rfl) n2928
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,-2,0,0] (by decide +kernel) (by rfl)
#print axioms n2428
end Sun34.PaperC.Five
