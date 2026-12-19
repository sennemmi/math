import CGenF5Level5
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M47 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n47 : R M47 G := by
  apply branch u v required M47 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M38) (by rfl) n38
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M46) (by rfl) n46
def M55 : List V := [(1,0,0,0,0,0,0,2),(0,1,-1,0,0,0,0,-2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n55 : R M55 G := by
  exact symmetry u v required M55 M46 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,1],[0,0,1,0,0,-1],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,0,-1],[0,0,0,0,1,-1]] (by rfl) n46
def M403 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n403 : R M403 G := by
  apply branch u v required M403 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[1,0,0,1,-1,0]] (target:=M338) (by rfl) n338
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,1],[1,-1,0,1,1,-1],[1,-1,0,1,0,0],[1,-1,0,1,0,-1]] (target:=M382) (by rfl) n382
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M402) (by rfl) n402
def M580 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n580 : R M580 G := by
  apply branch u v required M580 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[1,0,0,1,-1,0]] (target:=M522) (by rfl) n522
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,1],[1,-1,0,1,1,-1],[1,-1,0,1,0,0],[1,-1,0,1,0,-1]] (target:=M568) (by rfl) n568
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M579) (by rfl) n579
def M649 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n649 : R M649 G := by
  apply branch u v required M649 false P105
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,1,0,-1],[1,1,0,2,0,-1],[1,1,0,1,1,-1],[1,1,0,1,0,0],[1,1,0,1,0,-1]] (target:=M594) (by rfl) n594
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M641) (by rfl) n641
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M642) (by rfl) n642
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M793 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n793 : R M793 G := by
  apply branch u v required M793 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[1,0,1,0,-1,0]] (target:=M745) (by rfl) n745
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,1],[0,0,0,1,0,0],[1,-1,1,0,1,-1],[1,-1,1,0,0,0],[1,-1,1,0,0,-1]] (target:=M772) (by rfl) n772
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M790) (by rfl) n790
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M910 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n910 : R M910 G := by
  exact symmetry u v required M910 M909 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n909
def M942 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n942 : R M942 G := by
  apply branch u v required M942 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,1,1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M923) (by rfl) n923
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M938) (by rfl) n938
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M939) (by rfl) n939
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M960 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n960 : R M960 G := by
  apply branch u v required M960 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,4,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,-1,0,0,1,0],[-1,1,-1,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M958) (by rfl) n958
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,-4,4] (by decide +kernel) (by rfl)
def M1068 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1068 : R M1068 G := by
  apply branch u v required M1068 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M1058) (by rfl) n1058
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-1,0,0,1,-1,0]] (target:=M1067) (by rfl) n1067
def M1099 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n1099 : R M1099 G := by
  apply branch u v required M1099 false P26
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,0],[-1,-1,1,0,1,-1],[0,0,0,1,0,0],[2,2,0,0,-1,0],[2,2,0,0,-2,1],[3,3,0,0,-3,1]] (target:=M1081) (by rfl) n1081
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1097) (by rfl) n1097
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1130 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,2,-6)]
theorem n1130 : R M1130 G := by
  apply branch u v required M1130 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,1,-1],[2,-2,1,2,0,2,-1],[1,-1,0,2,0,1,-1],[0,0,0,0,1,0,0],[1,-1,0,1,0,2,-1],[1,-1,0,1,0,1,0],[2,-2,0,2,0,2,-1]] (target:=M1129) (by rfl) n1129
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,0,1,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,1]] (target:=M1111) (by rfl) n1111
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,1,-1]] (target:=M1111) (by rfl) n1111
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M1132 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n1132 : R M1132 G := by
  exact symmetry u v required M1132 M1036 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1],[0,1,0,0,2],[0,0,1,0,0],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n1036
def M1177 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1177 : R M1177 G := by
  apply branch u v required M1177 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M1151) (by rfl) n1151
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M1173) (by rfl) n1173
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1270 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n1270 : R M1270 G := by
  apply branch u v required M1270 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,1,0,0,0,0],[1,1,0,-1,1,0],[1,1,0,-1,0,1],[1,1,0,-1,0,0]] (target:=M1255) (by rfl) n1255
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1266) (by rfl) n1266
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1267) (by rfl) n1267
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M1324 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n1324 : R M1324 G := by
  apply branch u v required M1324 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,-3,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,0],[-3,3,-2,0,0,-3,1],[-2,2,-2,1,0,-2,0],[0,0,0,0,1,0,0],[-2,2,-2,0,0,-1,0],[-2,2,-2,0,0,-2,1],[-3,3,-3,0,0,-3,1]] (target:=M1129) (by rfl) n1129
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,1] (by decide +kernel) (by rfl)
def M1335 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1335 : R M1335 G := by
  apply branch u v required M1335 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,-1],[1,0,0,0,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,0],[1,0,-1,0,1,0,1],[2,0,-2,0,2,0,1]] (target:=M1332) (by rfl) n1332
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,-1,1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M1334) (by rfl) n1334
def M1373 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-4,2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1373 : R M1373 G := by
  apply branch u v required M1373 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M1359) (by rfl) n1359
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,-1,1,0,-1]] (target:=M1372) (by rfl) n1372
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M1418 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2)]
theorem n1418 : R M1418 G := by
  apply branch u v required M1418 false P26
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,1,0,0,1]] (target:=M1417) (by rfl) n1417
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M1470 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1470 : R M1470 G := by
  apply branch u v required M1470 false P72
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1454) (by rfl) n1454
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M1465) (by rfl) n1465
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M1513 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1513 : R M1513 G := by
  apply branch u v required M1513 false P41
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1492) (by rfl) n1492
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1512) (by rfl) n1512
def M1541 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1541 : R M1541 G := by
  apply branch u v required M1541 false P41
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1529) (by rfl) n1529
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1540) (by rfl) n1540
def M1584 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,-1,0,2,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1584 : R M1584 G := by
  apply branch u v required M1584 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,1,-1],[0,0,1,0,0,0],[1,0,1,1,-1,0],[1,0,1,0,0,0],[1,0,1,0,-1,1],[2,0,2,0,-2,1]] (target:=M1555) (by rfl) n1555
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1572) (by rfl) n1572
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1582) (by rfl) n1582
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
def M1603 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,6,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1603 : R M1603 G := by
  apply branch u v required M1603 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,1,-1,0],[1,-1,1,0,2,-1,0],[1,-1,1,0,1,0,0],[0,0,0,0,0,0,1],[1,-1,1,0,1,-1,0]] (target:=M1595) (by rfl) n1595
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1600) (by rfl) n1600
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M1610 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1610 : R M1610 G := by
  apply branch u v required M1610 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,-3,0,0,2],[-2,2,1,-2,0,0,1],[-1,1,0,0,0,0,0],[-3,3,0,-3,1,0,2],[-1,1,0,-1,0,1,0],[-1,1,0,-1,0,0,1],[-4,4,0,-4,0,0,3]] (target:=M1607) (by rfl) n1607
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1648 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,8,-2,-2),(0,0,0,0,2,8,-4,-2),(0,0,0,0,0,10,-4,-2)]
theorem n1648 : R M1648 G := by
  apply branch u v required M1648 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,1],[-1,1,-1,0,1,-1,1],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M1646) (by rfl) n1646
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M1672 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,0,1,0,6,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1672 : R M1672 G := by
  apply branch u v required M1672 false P18
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,1,-1,0],[1,-1,1,0,2,-1,0],[1,-1,1,0,1,0,0],[0,0,0,0,0,0,1],[1,-1,1,0,1,-1,0]] (target:=M1664) (by rfl) n1664
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1668) (by rfl) n1668
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M1679 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1679 : R M1679 G := by
  apply branch u v required M1679 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,2],[-2,2,1,0,-2,0,1],[-3,3,0,1,-3,0,2],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-4,4,0,0,-4,0,3]] (target:=M1677) (by rfl) n1677
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1707 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1707 : R M1707 G := by
  apply branch u v required M1707 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1696) (by rfl) n1696
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1704) (by rfl) n1704
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1712 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,8,0,-4),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1712 : R M1712 G := by
  exact symmetry u v required M1712 M1646 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-2],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1646
def M1719 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-4,-2),(0,0,0,0,0,8,-4,-2)]
theorem n1719 : R M1719 G := by
  apply branch u v required M1719 false P18
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[1,-1,1,1,0,1,-1],[-1,1,-1,0,1,-1,1],[-2,2,-2,0,0,-1,2],[-2,2,-2,0,0,-2,3],[-1,1,-1,0,0,-1,1]] (target:=M1717) (by rfl) n1717
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M1761 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1761 : R M1761 G := by
  apply branch u v required M1761 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1741) (by rfl) n1741
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1759) (by rfl) n1759
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1783 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1783 : R M1783 G := by
  apply branch u v required M1783 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,1,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1772) (by rfl) n1772
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1781) (by rfl) n1781
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1820 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,-2,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1820 : R M1820 G := by
  apply branch u v required M1820 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,1,-1],[1,0,1,1,-1,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[2,0,0,2,-2,1]] (target:=M1796) (by rfl) n1796
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1809) (by rfl) n1809
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1819) (by rfl) n1819
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
def M1835 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-2),(0,0,1,0,0,4,0,0),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1835 : R M1835 G := by
  apply branch u v required M1835 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,1,-1,0],[0,0,0,1,0,0,0],[1,-1,0,1,2,-1,0],[1,-1,0,1,1,0,0],[0,0,0,0,0,0,1],[1,-1,0,1,1,-1,0]] (target:=M1829) (by rfl) n1829
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1832) (by rfl) n1832
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M1842 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1842 : R M1842 G := by
  apply branch u v required M1842 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,2],[-1,1,0,0,0,0,0],[-2,2,-2,1,0,0,1],[-3,3,-3,0,1,0,2],[-1,1,-1,0,0,1,0],[-1,1,-1,0,0,0,1],[-4,4,-4,0,0,0,3]] (target:=M1840) (by rfl) n1840
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,0,0] (by decide +kernel) (by rfl)
def M1874 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,8,-2,-2),(0,0,0,0,2,8,-4,-2),(0,0,0,0,0,10,-4,-2)]
theorem n1874 : R M1874 G := by
  apply branch u v required M1874 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,-1,1,0,0],[-2,2,0,-2,0,1,0],[-2,2,0,-2,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M1873) (by rfl) n1873
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M1896 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,0,0),(0,0,0,1,0,6,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1896 : R M1896 G := by
  apply branch u v required M1896 false P18
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1892) (by rfl) n1892
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,0],[1,-1,1,0,1,0,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,0,0]] (target:=M1893) (by rfl) n1893
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M1902 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-2,-2),(0,0,0,0,0,8,-2,-2)]
theorem n1902 : R M1902 G := by
  apply branch u v required M1902 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,2],[-3,3,1,0,-3,0,2],[-2,2,0,1,-2,0,1],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[-1,1,0,0,-1,0,1],[-4,4,0,0,-4,0,3]] (target:=M1900) (by rfl) n1900
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M1935 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,8,-4,-2),(0,0,0,0,0,10,-4,-2)]
theorem n1935 : R M1935 G := by
  apply branch u v required M1935 false P22
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,1],[-1,1,0,0,0,-1,1],[-1,1,0,-1,1,-1,1],[-2,2,0,-2,0,-1,2],[-2,2,0,-2,0,-2,3],[-1,1,0,-1,0,-1,1]] (target:=M1933) (by rfl) n1933
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1992 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1992 : R M1992 G := by
  apply branch u v required M1992 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[1,0,0,1,-1,0]] (target:=M1979) (by rfl) n1979
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1990) (by rfl) n1990
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M2019 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2019 : R M2019 G := by
  apply branch u v required M2019 false P22
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M2002) (by rfl) n2002
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M2016) (by rfl) n2016
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[1,-1,0,0,2,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M2002) (by rfl) n2002
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
def M2050 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2050 : R M2050 G := by
  apply branch u v required M2050 false P41
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M2028) (by rfl) n2028
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M2039) (by rfl) n2039
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M2048) (by rfl) n2048
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,1],[1,0,0,-1,1,0]] (target:=M2028) (by rfl) n2028
def M2076 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2076 : R M2076 G := by
  apply branch u v required M2076 false P41
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,0,0],[1,0,0,1,-1,1],[1,0,0,1,-1,0]] (target:=M2065) (by rfl) n2065
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2075) (by rfl) n2075
def M2103 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-8,10),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2103 : R M2103 G := by
  apply branch u v required M2103 false P40
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0],[-1,0,1,-1,0,1,0],[-1,0,0,0,0,1,0],[-1,0,0,-1,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,-1,0,1,0]] (target:=M2100) (by rfl) n2100
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M2169 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2169 : R M2169 G := by
  apply branch u v required M2169 false P97
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-2,-2,1,0,0,0],[-1,-1,0,1,0,0],[-1,-1,0,0,1,0],[1,1,0,0,0,1],[1,1,0,0,0,0]] (target:=M2142) (by rfl) n2142
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,0],[1,0,0,1,1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M2156) (by rfl) n2156
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[-1,1,-1,1,0,-1],[1,-1,1,0,1,1],[0,0,0,0,0,1],[1,-1,1,0,0,1]] (target:=M2156) (by rfl) n2156
  · exact castRows u v required _ [[0,1,0,0,0,0],[-2,2,1,-2,0,0],[-1,1,0,0,0,0],[1,-1,0,1,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,0]] (target:=M2165) (by rfl) n2165
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M2190 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-8,10),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2190 : R M2190 G := by
  apply branch u v required M2190 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,0],[-1,0,0,0,0,1,0],[-1,0,-1,1,0,1,0],[-1,0,-1,0,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,-1,0,0,1,0]] (target:=M2186) (by rfl) n2186
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
def M2246 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2246 : R M2246 G := by
  apply branch u v required M2246 false P39
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M2230) (by rfl) n2230
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[1,0,0,0,1,-1]] (target:=M2238) (by rfl) n2238
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M2243) (by rfl) n2243
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,1,1],[1,0,-1,0,1,0]] (target:=M2230) (by rfl) n2230
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
#print axioms n47
end Sun34.PaperC.Five
