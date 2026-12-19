import CGenF5Level6
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M10513 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,-6,2),(0,0,0,0,2,-2,2,-2)]
theorem n10513 : R M10513 G := by
  apply branch u v required M10513 false P47
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,1,1],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M10498) (by rfl) n10498
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M10509) (by rfl) n10509
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M10533 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,6,0,0,-4),(0,0,0,0,0,2,-2,0)]
theorem n10533 : R M10533 G := by
  apply branch u v required M10533 false P20
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10524) (by rfl) n10524
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,-1],[0,0,0,1,0,0],[1,0,-1,1,1,-1],[-1,0,1,-1,0,1],[0,0,0,0,0,1]] (target:=M10526) (by rfl) n10526
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M10532) (by rfl) n10532
def M10542 : List V := [(1,0,0,0,0,2,-6,6),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,2,-4,4),(0,0,0,1,0,2,-8,8),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-10,6)]
theorem n10542 : R M10542 G := by
  exact symmetry u v required M10542 M8917 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-1],[0,0,0,1,0,-1],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n8917
def M10601 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-4,0,2),(0,0,1,0,0,-6,2,2),(0,0,0,1,0,-2,0,0),(0,0,0,0,2,-2,0,0)]
theorem n10601 : R M10601 G := by
  apply branch u v required M10601 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-1,1,-1,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M10587) (by rfl) n10587
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M10593) (by rfl) n10593
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,0]] (target:=M10600) (by rfl) n10600
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M10649 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-4,0,0,2),(0,0,1,0,-6,0,2,2),(0,0,0,1,-2,0,0,0),(0,0,0,0,0,2,0,-2)]
theorem n10649 : R M10649 G := by
  apply branch u v required M10649 false P59
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,1],[-1,-1,0,1,0,1],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M10634) (by rfl) n10634
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,1],[-1,0,0,0,0,1],[-1,0,0,-1,1,1],[-1,0,0,-1,0,1],[0,0,0,0,0,1]] (target:=M10647) (by rfl) n10647
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
def M10650 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,12,-10),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,0,-2)]
theorem n10650 : R M10650 G := by
  apply branch u v required M10650 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M7041) (by rfl) n7041
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M10692 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-2,2,-4)]
theorem n10692 : R M10692 G := by
  apply branch u v required M10692 false P36
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,1],[-1,-1,0,1,0,1],[-1,-1,0,0,1,1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M10674) (by rfl) n10674
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[1,0,1,0,0,-1]] (target:=M10686) (by rfl) n10686
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M10693 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-2,0,-2)]
theorem n10693 : R M10693 G := by
  exact symmetry u v required M10693 M10323 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n10323
def M10702 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n10702 : R M10702 G := by
  apply branch u v required M10702 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M10700) (by rfl) n10700
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M10701) (by rfl) n10701
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M10721 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,4,2,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n10721 : R M10721 G := by
  apply branch u v required M10721 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M10712) (by rfl) n10712
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1],[2,0,-1,2,0,2],[2,0,-2,3,0,2],[2,0,-2,2,1,2],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M10720) (by rfl) n10720
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,1,-2,2] (by decide +kernel) (by rfl)
def M10726 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,0,0,-2)]
theorem n10726 : R M10726 G := by
  exact symmetry u v required M10726 M2350 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n2350
def M10727 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,0,-2,0)]
theorem n10727 : R M10727 G := by
  exact symmetry u v required M10727 M1373 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n1373
def M10787 : List V := [(1,0,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n10787 : R M10787 G := by
  exact symmetry u v required M10787 M2396 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,1],[0,0,1,0,3],[0,1,0,0,2],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2396
def M10808 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n10808 : R M10808 G := by
  exact symmetry u v required M10808 M10720 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n10720
def M10887 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,6,-2,-4,0)]
theorem n10887 : R M10887 G := by
  apply branch u v required M10887 false P17
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1],[0,0,1,0,0,0],[2,0,-2,3,0,-2],[2,0,-2,2,1,-2],[-1,0,1,-1,0,1],[-3,0,3,-3,0,2]] (target:=M10869) (by rfl) n10869
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[-2,0,2,1,-2,0],[-2,0,2,0,-1,0],[1,0,-1,0,1,0],[3,0,-3,0,3,-1]] (target:=M10885) (by rfl) n10885
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
def M10944 : List V := [(1,0,0,0,0,4,-6,4),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-8,4),(0,0,0,0,0,6,-14,8)]
theorem n10944 : R M10944 G := by
  apply branch u v required M10944 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-5,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,0,4,4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,0,-4,-4,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,-1],[-1,0,1,1,-1,-1,0],[-1,0,0,2,-1,-1,0],[-1,0,0,1,0,-1,0],[-1,0,0,1,-1,0,0],[-2,0,0,2,-2,-2,1],[-3,0,0,3,-3,-3,1]] (target:=M10943) (by rfl) n10943
def M10958 : List V := [(1,0,0,0,0,2,-4,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,4,-10,0),(0,0,0,1,0,4,-12,2),(0,0,0,0,2,4,-10,0),(0,0,0,0,0,6,-14,0)]
theorem n10958 : R M10958 G := by
  exact symmetry u v required M10958 M6986 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,-1],[0,0,1,0,0,-1],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n6986
def M11000 : List V := [(1,0,0,0,0,8,-10,0),(0,1,0,0,0,2,-4,0),(0,0,1,0,0,6,-8,0),(0,0,0,1,0,6,-10,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,10,-14,0)]
theorem n11000 : R M11000 G := by
  apply branch u v required M11000 false P78
  apply ten
  · exact castRows u v required _ [[5,6,0,0,0,5,-5],[2,2,1,0,0,2,-2],[4,4,0,1,0,4,-4],[5,5,0,0,1,5,-5],[2,2,0,0,0,3,-2],[7,7,0,0,0,7,-6],[1,1,0,0,0,1,-1]] (target:=M10996) (by rfl) n10996
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-4,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,0] (by decide +kernel) (by rfl)
def M11058 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,0,2)]
theorem n11058 : R M11058 G := by
  apply branch u v required M11058 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1],[0,0,1,0,0],[-1,0,1,1,-1],[-1,0,1,0,0],[1,0,-1,0,1]] (target:=M11046) (by rfl) n11046
  · exact castRows u v required _ [[-1,1,0,1,-1],[0,0,1,0,0],[-1,0,0,2,-1],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M11057) (by rfl) n11057
def M11098 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,2,2),(0,0,1,0,0,-4,2,4),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,0,0,-2)]
theorem n11098 : R M11098 G := by
  apply branch u v required M11098 false P45
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,-1,1],[-1,0,0,1,-1,1],[-1,0,0,0,0,1],[0,0,0,0,0,1],[-1,0,0,0,-1,1]] (target:=M11088) (by rfl) n11088
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[1,0,-1,1,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,0]] (target:=M11097) (by rfl) n11097
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M11122 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n11122 : R M11122 G := by
  apply branch u v required M11122 false P13
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,-1],[0,0,1,0,0,0,0],[-2,0,0,1,-2,0,-1],[-2,0,0,0,-1,0,-1],[-1,0,0,0,-1,1,-1],[-1,0,0,0,-1,0,0],[-2,0,0,0,-2,0,-1]] (target:=M11120) (by rfl) n11120
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,-1],[0,0,1,0,0,0,0],[-1,0,1,1,-1,1,-1],[-1,0,1,0,0,1,-1],[0,0,0,0,0,1,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,1,-1]] (target:=M11121) (by rfl) n11121
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M11153 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,4,0,2,-4),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n11153 : R M11153 G := by
  apply branch u v required M11153 false P15
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[1,0,0,1,0,0],[0,0,0,0,0,1]] (target:=M11140) (by rfl) n11140
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M11142) (by rfl) n11142
  · exact castRows u v required _ [[-1,2,0,-1,0,0],[-1,1,1,-1,0,0],[-2,2,0,-1,0,0],[-2,2,0,-2,1,0],[1,-1,0,1,0,0],[0,0,0,0,0,1]] (target:=M11152) (by rfl) n11152
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M11157 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,0,-2,0)]
theorem n11157 : R M11157 G := by
  exact symmetry u v required M11157 M2494 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n2494
def M11168 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,-2,0,0,-2),(0,0,1,-1,0,0,0,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n11168 : R M11168 G := by
  apply branch u v required M11168 false P102
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,0,0,-1],[-1,0,0,1,0,-1],[-1,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M11164) (by rfl) n11164
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M11170 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n11170 : R M11170 G := by
  exact symmetry u v required M11170 M6541 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,1,-1],[-1,0,1,0,2,-3],[-1,1,0,0,1,-2],[-1,0,0,1,2,-4],[0,0,0,0,-1,1],[0,0,0,0,0,-1]] (by rfl) n6541
def M11186 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,2,-2,0)]
theorem n11186 : R M11186 G := by
  apply branch u v required M11186 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[0,0,0,0,0,1]] (target:=M11178) (by rfl) n11178
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M11185) (by rfl) n11185
def M11192 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n11192 : R M11192 G := by
  exact symmetry u v required M11192 M2460 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n2460
def M11261 : List V := [(1,0,0,0,0,-2,2,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-4,2,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,2,-2,0)]
theorem n11261 : R M11261 G := by
  apply branch u v required M11261 false P8
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0],[-1,0,0,0,0,0],[-2,0,-2,1,0,0],[-2,0,-2,0,1,0],[1,0,1,0,0,1],[-1,0,-1,0,0,0]] (target:=M11245) (by rfl) n11245
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M11253) (by rfl) n11253
  · exact castRows u v required _ [[1,0,1,0,0,0],[1,-1,2,0,0,0],[2,-2,2,1,0,0],[2,-2,2,0,1,0],[-1,1,-1,0,0,1],[1,-1,1,0,0,0]] (target:=M11259) (by rfl) n11259
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
def M11271 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n11271 : R M11271 G := by
  exact symmetry u v required M11271 M2460 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-1,1],[-1,1,0,0,1,-1],[-1,0,1,0,2,-2],[-1,0,0,1,1,-2],[0,0,0,0,0,-1],[0,0,0,0,-1,0]] (by rfl) n2460
def M11277 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-4,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,0,0,2,0)]
theorem n11277 : R M11277 G := by
  exact symmetry u v required M11277 M2494 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,1],[-1,0,1,0,3],[-1,1,0,0,2],[-1,0,0,1,2],[0,0,0,0,-1]] (by rfl) n2494
def M11289 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,4,0,4,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0)]
theorem n11289 : R M11289 G := by
  apply branch u v required M11289 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,-8,0,0,0,4,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [29,-30,0,29,0,15,29,-35] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-19,18,0,0,-19,-9,0,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-1,-7,7,0,-3,7,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,0,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M2470) (by rfl) n2470
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,-2,1] (by decide +kernel) (by rfl)
def M11316 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,12),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,0,2,0,12),(0,0,0,0,0,0,2,16),(0,0,0,0,0,0,0,20)]
theorem n11316 : R M11316 G := by
  apply branch u v required M11316 false P58
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,-6,-1,0,0,6,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,0,-7,0,0,6,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,0,-1,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,0,1,-1,1,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,1,-1],[1,0,0,0,1,-1,2,-1],[-1,0,0,0,-1,1,-1,1]] (target:=M11315) (by rfl) n11315
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,-1,0,0,1,0,0],[-1,1,-1,0,0,0,1,0],[1,-1,1,0,0,0,0,0]] (target:=M11315) (by rfl) n11315
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,6,-1,-6,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [6,-6,-1,0,6,0,6,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-6,0,5,-6,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [6,0,-7,0,6,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [18,0,-1,-18,18,0,18,-12] (by decide +kernel) (by rfl)
#print axioms n10513
end Sun34.PaperC.Five
