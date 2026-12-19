import CGenF5Level14
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M11332 : List V := [(1,0,0,0,2,0,0,0)]
theorem n11332 : R M11332 G := by
  apply branch u v required M11332 false P6
  apply ten
  · exact castRows u v required _ [[-1,0],[1,1]] (target:=M2817) (by rfl) n2817
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1],[-1,0]] (target:=M5116) (by rfl) n5116
  · exact castRows u v required _ [[0,1],[-1,0]] (target:=M5117) (by rfl) n5117
  · exact castRows u v required _ [[0,1],[-1,1]] (target:=M7049) (by rfl) n7049
  · exact castRows u v required _ [[0,1],[-1,1]] (target:=M9023) (by rfl) n9023
  · exact castRows u v required _ [[0,1],[-1,1]] (target:=M9024) (by rfl) n9024
  · exact castRows u v required _ [[0,1],[1,0]] (target:=M10656) (by rfl) n10656
  · exact castRows u v required _ [[0,1],[1,0]] (target:=M10657) (by rfl) n10657
  · exact castRows u v required _ [[0,1],[1,0]] (target:=M11331) (by rfl) n11331
#print axioms n11332
end Sun34.PaperC.Five
