import CGenF5Level11
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5115 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2)]
theorem n5115 : R M5115 G := by
  exact symmetry u v required M5115 M4924 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0],[0,0,1],[0,1,0]] (by rfl) n4924
def M7049 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0)]
theorem n7049 : R M7049 G := by
  apply branch u v required M7049 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[-1,0,0],[1,0,1]] (target:=M5517) (by rfl) n5517
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,0]] (target:=M5857) (by rfl) n5857
  · exact castRows u v required _ [[-1,2,-1],[-2,2,-1],[1,-1,1]] (target:=M5858) (by rfl) n5858
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,1,0]] (target:=M6202) (by rfl) n6202
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,1]] (target:=M6423) (by rfl) n6423
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,0,1]] (target:=M6757) (by rfl) n6757
  · exact castRows u v required _ [[0,1,0],[0,0,1],[1,0,0]] (target:=M7048) (by rfl) n7048
def M7772 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0)]
theorem n7772 : R M7772 G := by
  apply branch u v required M7772 false P8
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[1,0,0,1]] (target:=M7500) (by rfl) n7500
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1],[1,-1,1,1],[0,0,0,1],[-1,1,0,-1]] (target:=M7503) (by rfl) n7503
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,0],[0,0,1,0],[0,0,0,1]] (target:=M7559) (by rfl) n7559
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,1,0],[0,0,0,1]] (target:=M7650) (by rfl) n7650
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[1,0,-1,1]] (target:=M7771) (by rfl) n7771
def M10656 : List V := [(1,0,0,0,2,0,0,0),(0,1,-1,0,2,0,-2,0)]
theorem n10656 : R M10656 G := by
  apply branch u v required M10656 false P11
  apply ten
  · exact castRows u v required _ [[-1,0,0],[-1,-1,1],[1,1,0]] (target:=M9025) (by rfl) n9025
  · exact castRows u v required _ [[0,1,0],[-1,0,0],[-1,0,-1]] (target:=M9575) (by rfl) n9575
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[-1,1,-1]] (target:=M10096) (by rfl) n10096
  · exact castRows u v required _ [[0,1,0],[-1,1,1],[-1,1,0]] (target:=M7773) (by rfl) n7773
  · exact castRows u v required _ [[0,1,0],[0,0,1],[-1,1,0]] (target:=M10349) (by rfl) n10349
  · exact castRows u v required _ [[1,1,-1],[1,0,0],[-1,0,1]] (target:=M10350) (by rfl) n10350
  · exact castRows u v required _ [[0,1,0],[1,0,0],[1,0,-1]] (target:=M10654) (by rfl) n10654
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1] (by decide +kernel) (by rfl)
def M10659 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,-1,0,0,2,-2)]
theorem n10659 : R M10659 G := by
  exact symmetry u v required M10659 M5114 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0],[0,0,1],[0,1,0]] (by rfl) n5114
def M11330 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,0,2,-2)]
theorem n11330 : R M11330 G := by
  apply branch u v required M11330 false P60
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0]] (target:=M11275) (by rfl) n11275
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,1],[-1,0,-1,0]] (target:=M11319) (by rfl) n11319
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[-1,0,0,-1]] (target:=M11326) (by rfl) n11326
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M11326) (by rfl) n11326
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,-1],[-1,1,0,0],[-1,1,0,-1]] (target:=M11328) (by rfl) n11328
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (target:=M11275) (by rfl) n11275
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,0],[0,0,0,1],[-1,0,1,0]] (target:=M11329) (by rfl) n11329
  · exact castRows u v required _ [[-1,1,0,1],[0,0,1,0],[0,0,0,1],[1,0,0,-1]] (target:=M11189) (by rfl) n11189
#print axioms n5115
end Sun34.PaperC.Five
