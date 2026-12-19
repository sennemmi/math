import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M46 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-2),(0,0,1,-1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n46 : R M46 G := by
  apply branch u v required M46 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,0,0,1],[-1,0,1,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M45) (by rfl) n45
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M69 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,0,2),(0,0,1,-1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n69 : R M69 G := by
  apply branch u v required M69 false P24
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,0,0,0],[-1,1,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M67) (by rfl) n67
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M219 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n219 : R M219 G := by
  apply branch u v required M219 false P102
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,1,0,-1],[1,1,0,2,0,-1],[1,1,0,1,1,-1],[1,1,0,1,0,0],[1,1,0,1,0,-1]] (target:=M86) (by rfl) n86
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,-1,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M146) (by rfl) n146
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M213) (by rfl) n213
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M338 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n338 : R M338 G := by
  apply branch u v required M338 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,-1,0,0],[1,1,0,1,-1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,-1,1,0],[1,1,0,0,-1,0,1],[2,2,0,0,-2,0,1]] (target:=M267) (by rfl) n267
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,1],[-2,2,-2,0,1,-2,2],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M325) (by rfl) n325
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M330) (by rfl) n330
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M337) (by rfl) n337
def M402 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,8,-4),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n402 : R M402 G := by
  apply branch u v required M402 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[1,0,0,0,1,-1,0]] (target:=M400) (by rfl) n400
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M522 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n522 : R M522 G := by
  apply branch u v required M522 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,-1,0,0],[1,1,0,1,-1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,-1,1,0],[1,1,0,0,-1,0,1],[2,2,0,0,-2,0,1]] (target:=M444) (by rfl) n444
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,1],[-2,2,-2,0,1,-2,2],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M511) (by rfl) n511
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M514) (by rfl) n514
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M521) (by rfl) n521
def M579 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n579 : R M579 G := by
  apply branch u v required M579 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M577) (by rfl) n577
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M642 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n642 : R M642 G := by
  exact symmetry u v required M642 M641 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1,-1],[0,1,0,0,1,-1],[0,0,1,0,2,-2],[0,0,0,1,2,-2],[0,0,0,0,2,-1],[0,0,0,0,3,-2]] (by rfl) n641
def M745 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n745 : R M745 G := by
  apply branch u v required M745 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,-1,0,0],[1,1,0,1,-1,0,0],[1,1,0,0,0,0,0],[1,1,0,0,-1,1,0],[1,1,0,0,-1,0,1],[2,2,0,0,-2,0,1]] (target:=M682) (by rfl) n682
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M689) (by rfl) n689
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[-1,1,0,0,0,0,0],[-2,2,0,-2,1,0,0],[-2,2,0,-2,0,1,0],[-2,2,0,-2,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M739) (by rfl) n739
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M743) (by rfl) n743
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M790 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-2),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n790 : R M790 G := by
  apply branch u v required M790 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M786) (by rfl) n786
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-1,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M860 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n860 : R M860 G := by
  apply branch u v required M860 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M827) (by rfl) n827
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,-1]] (target:=M849) (by rfl) n849
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M859) (by rfl) n859
def M909 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n909 : R M909 G := by
  apply branch u v required M909 false P38
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[1,0,1,1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M902) (by rfl) n902
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[1,0,-1,1,0,0,0]] (target:=M908) (by rfl) n908
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M939 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n939 : R M939 G := by
  exact symmetry u v required M939 M938 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n938
def M958 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n958 : R M958 G := by
  apply branch u v required M958 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,0],[4,0,1,4,0,-4,0,1],[3,0,0,4,0,-3,0,1],[0,0,0,0,1,0,0,0],[4,0,0,4,0,-3,0,1],[4,0,0,4,0,-4,1,1],[2,0,0,2,0,-2,0,1],[5,0,0,5,0,-5,0,2]] (target:=M955) (by rfl) n955
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M1008 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1008 : R M1008 G := by
  apply branch u v required M1008 false P38
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M981) (by rfl) n981
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M994) (by rfl) n994
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1006) (by rfl) n1006
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1036 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n1036 : R M1036 G := by
  apply branch u v required M1036 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,1,0],[0,0,0,1,0,0],[1,1,0,0,0,0],[1,1,0,0,-1,1],[1,1,0,0,-1,0]] (target:=M1023) (by rfl) n1023
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1034) (by rfl) n1034
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1058 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n1058 : R M1058 G := by
  apply branch u v required M1058 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,-1,1,0,1,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M1053) (by rfl) n1053
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1097 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,4,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n1097 : R M1097 G := by
  apply branch u v required M1097 false P47
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[-2,0,1,0,-2,2,-2],[-2,0,0,1,-2,2,-2],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[3,0,0,0,3,-3,2]] (target:=M1094) (by rfl) n1094
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[2,-2,1,0,2,0,0],[2,-2,0,1,2,0,0],[0,0,0,0,1,0,0],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-3,3,0,0,-3,0,-1]] (target:=M1095) (by rfl) n1095
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M1129 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n1129 : R M1129 G := by
  apply branch u v required M1129 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,0,4,-4,0,2],[3,0,1,0,3,-3,0,1],[1,0,0,1,1,-1,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[3,0,0,0,3,-3,0,2],[5,0,0,0,5,-5,0,3]] (target:=M1127) (by rfl) n1127
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,-4,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M1173 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1173 : R M1173 G := by
  apply branch u v required M1173 false P28
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M1164) (by rfl) n1164
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0],[1,0,0,1,0,0,0],[1,0,-1,2,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[2,0,-2,2,0,0,1]] (target:=M1170) (by rfl) n1170
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1267 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n1267 : R M1267 G := by
  exact symmetry u v required M1267 M1266 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1,-1],[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,1,-1],[0,0,0,0,1,0],[0,0,0,0,2,-1]] (by rfl) n1266
def M1320 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n1320 : R M1320 G := by
  apply branch u v required M1320 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,-1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M1317) (by rfl) n1317
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1332 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,10)]
theorem n1332 : R M1332 G := by
  apply branch u v required M1332 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,1,0],[0,0,1,0,0,0,0,0],[-1,0,1,0,0,0,1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,0,-1,1],[-1,0,1,-1,0,0,1,0]] (target:=M1331) (by rfl) n1331
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,0] (by decide +kernel) (by rfl)
def M1359 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-4,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n1359 : R M1359 G := by
  apply branch u v required M1359 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,1],[-1,0,0,0,0,0,0],[-2,0,-2,1,0,0,1],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,0],[-1,0,-1,0,0,0,1],[-3,0,-3,0,0,0,2]] (target:=M1352) (by rfl) n1352
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0],[-2,2,-1,0,0,0,0],[-1,1,-1,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,1,0],[-2,2,-2,0,0,0,1],[-3,3,-3,0,0,0,1]] (target:=M1358) (by rfl) n1358
  · exact castRows u v required _ [[-2,3,0,-2,0,-2,1],[-1,1,1,-1,0,-1,0],[-2,2,0,-1,0,-2,1],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[-1,1,0,-1,0,-1,1],[-3,3,0,-3,0,-3,2]] (target:=M1352) (by rfl) n1352
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,4,-5] (by decide +kernel) (by rfl)
def M1372 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-4,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n1372 : R M1372 G := by
  apply branch u v required M1372 false P79
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,1],[-2,0,-2,1,0,0,2],[0,0,0,0,1,0,0],[-1,0,-1,0,0,1,1],[-1,0,-1,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M1368) (by rfl) n1368
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0] (by decide +kernel) (by rfl)
def M1417 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,10)]
theorem n1417 : R M1417 G := by
  apply branch u v required M1417 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,-2,1],[-2,2,-1,0,0,0,-2,1],[-1,1,-1,1,0,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,1,0,0,0,1,0],[-2,2,-2,0,0,0,-2,1]] (target:=M1416) (by rfl) n1416
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,-1] (by decide +kernel) (by rfl)
def M1430 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4)]
theorem n1430 : R M1430 G := by
  apply branch u v required M1430 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[1,0,1,0,0,-1,0]] (target:=M1428) (by rfl) n1428
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M1454 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1454 : R M1454 G := by
  apply branch u v required M1454 false P90
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M1448) (by rfl) n1448
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,-1],[1,0,0,1,0,1,-1],[1,0,-1,2,0,1,-1],[0,0,0,0,1,0,0],[1,0,-1,1,0,2,-1],[1,0,-1,1,0,1,0],[2,0,-2,2,0,2,-1]] (target:=M1452) (by rfl) n1452
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,2] (by decide +kernel) (by rfl)
def M1492 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,-2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1492 : R M1492 G := by
  apply branch u v required M1492 false P78
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[-1,0,1,-1,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M1490) (by rfl) n1490
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M1512 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,-2),(0,0,0,1,0,0,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1512 : R M1512 G := by
  apply branch u v required M1512 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,-1],[-2,2,0,0,-1,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,0,-1]] (target:=M1505) (by rfl) n1505
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M1511) (by rfl) n1511
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M1540 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1540 : R M1540 G := by
  apply branch u v required M1540 false P73
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,-1,0,-1],[-1,1,0,0,0,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-1,1,0,0,-1,0,-1]] (target:=M1539) (by rfl) n1539
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M1572 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1572 : R M1572 G := by
  apply branch u v required M1572 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M1553) (by rfl) n1553
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,-1,1,1,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,0],[1,0,-1,0,1,0,1],[1,0,-1,0,1,0,0]] (target:=M1570) (by rfl) n1570
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M1595 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,6,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n1595 : R M1595 G := by
  exact symmetry u v required M1595 M511 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,-1,1,0,1],[-1,0,1,-2,1,0,2],[-1,1,0,-3,2,0,3],[0,0,0,-4,3,0,3],[0,0,0,-4,3,1,3],[0,0,0,-4,3,0,4],[0,0,0,-1,1,0,0]] (by rfl) n511
def M1600 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,6,0,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1600 : R M1600 G := by
  apply branch u v required M1600 false P104
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,3,0,0,0,-1,0],[2,0,3,0,0,0,-1,0],[1,0,1,1,0,0,-1,0],[2,0,2,0,1,0,-1,0],[1,0,1,0,0,1,-1,0],[1,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,1],[4,0,4,0,0,0,-1,0]] (target:=M1598) (by rfl) n1598
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M1607 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n1607 : R M1607 G := by
  exact symmetry u v required M1607 M1094 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,-1],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (by rfl) n1094
def M1637 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,2),(0,0,1,0,0,2,-2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1637 : R M1637 G := by
  apply branch u v required M1637 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1629) (by rfl) n1629
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1634) (by rfl) n1634
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1646 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,8,0,-4),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1646 : R M1646 G := by
  apply branch u v required M1646 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,-1,-1],[2,2,0,1,0,2,-2,-2],[2,2,0,0,1,2,-2,-2],[3,3,0,0,0,4,-3,-3],[3,3,0,0,0,3,-2,-3],[1,1,0,0,0,1,-1,0],[1,1,0,0,0,1,-1,-1]] (target:=M1645) (by rfl) n1645
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,3,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
def M1654 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,6,-4,-2),(0,0,0,0,0,8,-4,-2)]
theorem n1654 : R M1654 G := by
  apply branch u v required M1654 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,1],[1,-1,1,0,1,1,-1],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M1652) (by rfl) n1652
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M1664 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n1664 : R M1664 G := by
  exact symmetry u v required M1664 M511 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,-1,1,1,0],[-1,0,1,-2,1,2,0],[-1,1,0,-3,2,3,0],[0,0,0,-4,3,3,0],[0,0,0,-4,3,3,1],[0,0,0,-4,3,4,0],[0,0,0,-1,1,0,0]] (by rfl) n511
def M1668 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,6,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1668 : R M1668 G := by
  apply branch u v required M1668 false P104
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,3,0,0,0,-1,0],[2,0,3,0,0,0,-1,0],[2,0,2,1,0,0,-1,0],[1,0,1,0,1,0,-1,0],[1,0,1,0,0,1,-1,0],[1,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,1],[4,0,4,0,0,0,-1,0]] (target:=M1416) (by rfl) n1416
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M1677 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,6,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n1677 : R M1677 G := by
  apply branch u v required M1677 false P25
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1,0],[1,0,0,1,0,0,-1,0],[1,0,-1,2,0,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,0,-1,1],[-1,0,1,-1,0,0,1,0]] (target:=M1676) (by rfl) n1676
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M1696 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1696 : R M1696 G := by
  apply branch u v required M1696 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,1],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,1,-1,0,1]] (target:=M1695) (by rfl) n1695
def M1717 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,6,0,-6),(0,0,0,0,0,8,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1717 : R M1717 G := by
  exact symmetry u v required M1717 M1652 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-2],[0,0,1,0,0,0,1],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1652
def M1741 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1741 : R M1741 G := by
  apply branch u v required M1741 false P80
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[1,0,-1,1,0,0,0]] (target:=M1740) (by rfl) n1740
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1759 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1759 : R M1759 G := by
  apply branch u v required M1759 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[-2,2,0,0,-1,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-2,2,0,0,-2,0,-1]] (target:=M1753) (by rfl) n1753
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M1758) (by rfl) n1758
def M1781 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1781 : R M1781 G := by
  apply branch u v required M1781 false P76
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,-1],[-1,1,0,0,-1,1,-1],[-1,1,0,0,-1,0,0],[-1,1,0,0,-1,0,-1]] (target:=M1780) (by rfl) n1780
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1796 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,-1,0,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6)]
theorem n1796 : R M1796 G := by
  apply branch u v required M1796 false P39
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,0,0,1],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1794) (by rfl) n1794
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1809 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1809 : R M1809 G := by
  apply branch u v required M1809 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M1794) (by rfl) n1794
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M1808) (by rfl) n1808
#print axioms n46
end Sun34.PaperC.Five
