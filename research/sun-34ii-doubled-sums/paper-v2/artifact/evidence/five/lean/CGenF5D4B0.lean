import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M38 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n38 : R M38 G := by
  apply branch u v required M38 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M37) (by rfl) n37
def M45 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n45 : R M45 G := by
  exact symmetry u v required M45 M37 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,1],[0,1,0,0,0,0,-1],[0,0,0,1,0,0,-2],[0,0,1,0,0,0,-3],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n37
def M67 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n67 : R M67 G := by
  apply branch u v required M67 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,1,0,0,0,0],[1,0,0,1,0,-1,1,0],[1,0,0,1,0,-1,0,1],[1,0,0,1,0,-1,0,0]] (target:=M64) (by rfl) n64
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-1,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,2,-1,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-2,1,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M146 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n146 : R M146 G := by
  apply branch u v required M146 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,2,-1],[-1,1,0,0,0,1,-1],[-2,2,-2,1,0,2,-1],[-1,1,-1,0,1,1,-1],[-1,1,-1,0,0,2,-1],[-1,1,-1,0,0,1,0],[-3,3,-3,0,0,3,-1]] (target:=M132) (by rfl) n132
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M144) (by rfl) n144
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M213 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n213 : R M213 G := by
  apply branch u v required M213 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,2,-1],[-1,1,0,0,0,1,-1],[-2,2,-2,1,0,2,-1],[-1,1,-1,0,1,1,-1],[-1,1,-1,0,0,2,-1],[-1,1,-1,0,0,1,0],[-3,3,-3,0,0,3,-1]] (target:=M202) (by rfl) n202
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M211) (by rfl) n211
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M325 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n325 : R M325 G := by
  apply branch u v required M325 true P4
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-4,0,-1,4,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M290) (by rfl) n290
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,2,0,0,1,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M305) (by rfl) n305
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,-1,2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,2,0,0,0,-1,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M316) (by rfl) n316
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,2,0,1,-2,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M324) (by rfl) n324
def M382 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n382 : R M382 G := by
  apply branch u v required M382 false P25
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,0,0],[2,2,1,0,-2,0,0],[0,0,0,1,0,0,0],[2,2,0,0,-1,0,0],[2,2,0,0,-2,1,0],[2,2,0,0,-2,0,1],[3,3,0,0,-3,0,1]] (target:=M368) (by rfl) n368
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,-2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M379) (by rfl) n379
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M400 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,8,-4),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,8,-4),(0,0,0,0,0,0,10,-4)]
theorem n400 : R M400 G := by
  apply branch u v required M400 false P105
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,0,-1],[1,1,0,1,0,1,0,-1],[2,2,0,0,1,2,0,-2],[2,2,0,0,0,3,0,-2],[2,2,0,0,0,2,1,-2],[2,2,0,0,0,2,0,-1],[1,1,0,0,0,1,0,-1]] (target:=M397) (by rfl) n397
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,1] (by decide +kernel) (by rfl)
def M511 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n511 : R M511 G := by
  apply branch u v required M511 true P4
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M467) (by rfl) n467
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,-8,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,1,0,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M483) (by rfl) n483
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,0,0,-1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M496) (by rfl) n496
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,0,-2,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M510) (by rfl) n510
def M568 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n568 : R M568 G := by
  apply branch u v required M568 false P24
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,0,0],[2,2,1,0,-2,0,0],[0,0,0,1,0,0,0],[2,2,0,0,-1,0,0],[2,2,0,0,-2,1,0],[2,2,0,0,-2,0,1],[3,3,0,0,-3,0,1]] (target:=M558) (by rfl) n558
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,-2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M565) (by rfl) n565
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M577 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,8,-4),(0,0,0,0,0,0,10,-4)]
theorem n577 : R M577 G := by
  apply branch u v required M577 false P104
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,0,-1],[2,2,0,1,0,2,0,-2],[1,1,0,0,1,1,0,-1],[2,2,0,0,0,3,0,-2],[2,2,0,0,0,2,1,-2],[2,2,0,0,0,2,0,-1],[1,1,0,0,0,1,0,-1]] (target:=M575) (by rfl) n575
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,0,1] (by decide +kernel) (by rfl)
def M641 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n641 : R M641 G := by
  apply branch u v required M641 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,2,-1],[-2,2,1,-2,0,2,-1],[-1,1,0,0,0,1,-1],[-1,1,0,-1,1,1,-1],[-1,1,0,-1,0,2,-1],[-1,1,0,-1,0,1,0],[-3,3,0,-3,0,3,-1]] (target:=M632) (by rfl) n632
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M640) (by rfl) n640
def M739 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n739 : R M739 G := by
  apply branch u v required M739 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,-1,4,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M706) (by rfl) n706
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,0,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,2,0,0,1,0,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M719) (by rfl) n719
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,0,4,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,2,0,0,1,-2,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M728) (by rfl) n728
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,4,0,-1,2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,2,0,0,-1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M738) (by rfl) n738
def M772 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n772 : R M772 G := by
  apply branch u v required M772 false P28
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,0,0],[0,0,1,0,0,0,0],[2,2,0,1,-2,0,0],[2,2,0,0,-1,0,0],[2,2,0,0,-2,1,0],[2,2,0,0,-2,0,1],[3,3,0,0,-3,0,1]] (target:=M762) (by rfl) n762
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M769) (by rfl) n769
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M786 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-2),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,8,-4),(0,0,0,0,0,0,10,-4)]
theorem n786 : R M786 G := by
  apply branch u v required M786 false P104
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,0,-1],[2,2,0,1,0,2,0,-2],[1,1,0,0,1,1,0,-1],[2,2,0,0,0,3,0,-2],[2,2,0,0,0,2,1,-2],[2,2,0,0,0,2,0,-1],[1,1,0,0,0,1,0,-1]] (target:=M783) (by rfl) n783
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,-1] (by decide +kernel) (by rfl)
def M827 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n827 : R M827 G := by
  apply branch u v required M827 false P45
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[1,0,1,0,1,-1,0],[-2,0,0,1,-2,2,-1],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M822) (by rfl) n822
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M859 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-4,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n859 : R M859 G := by
  apply branch u v required M859 false P97
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[-2,-2,1,0,0,0,0],[1,1,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,0],[1,1,0,0,0,0,1],[-1,-1,0,0,0,0,0]] (target:=M854) (by rfl) n854
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M880 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n880 : R M880 G := by
  apply branch u v required M880 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M867) (by rfl) n867
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M879) (by rfl) n879
def M902 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,2)]
theorem n902 : R M902 G := by
  apply branch u v required M902 false P26
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1,0],[-2,0,3,-2,0,0,-2,1],[-2,0,2,-1,0,0,-2,1],[0,0,0,0,1,0,0,0],[-2,0,2,-2,0,1,-2,1],[-2,0,2,-2,0,0,-1,1],[-1,0,1,-1,0,0,-1,1],[-3,0,3,-3,0,0,-3,2]] (target:=M901) (by rfl) n901
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
def M938 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n938 : R M938 G := by
  apply branch u v required M938 false P72
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,1,0,0,1,-1]] (target:=M928) (by rfl) n928
  · exact castRows u v required _ [[1,1,0,1,0,0,0],[1,0,1,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[1,0,0,1,0,0,1],[2,0,0,2,0,0,1]] (target:=M934) (by rfl) n934
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M955 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n955 : R M955 G := by
  apply branch u v required M955 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,7,-1,0,0,-6,0,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,2,0,0,-1,0,1,-1],[1,0,1,1,0,-1,0,1,-1],[0,0,0,0,1,0,0,0,0],[1,0,1,0,0,0,0,1,-1],[1,0,1,0,0,-1,1,1,-1],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,1,0,-1,1]] (target:=M954) (by rfl) n954
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,9,0,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,0,-9,9,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,0,0,9,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,-6,0,9] (by decide +kernel) (by rfl)
def M994 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n994 : R M994 G := by
  apply branch u v required M994 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[2,0,2,0,0,-2,1]] (target:=M988) (by rfl) n988
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M993) (by rfl) n993
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M1006 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1006 : R M1006 G := by
  apply branch u v required M1006 false P47
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[-2,0,1,0,-2,2,-1],[-1,0,0,1,-1,1,-1],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M1001) (by rfl) n1001
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,1,0],[1,0,0,-1,1,0,1],[1,0,0,-1,1,0,0]] (target:=M1005) (by rfl) n1005
def M1023 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0)]
theorem n1023 : R M1023 G := by
  apply branch u v required M1023 false P42
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1021) (by rfl) n1021
  · exact castRows u v required _ [[1,1,-1,1,0,0,0],[2,0,-1,2,0,0,1],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[2,0,-2,2,0,0,1]] (target:=M558) (by rfl) n558
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1034 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n1034 : R M1034 G := by
  apply branch u v required M1034 false P25
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M1029) (by rfl) n1029
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,1],[-1,0,0,1,-1,0,0]] (target:=M565) (by rfl) n565
def M1053 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,6,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n1053 : R M1053 G := by
  apply branch u v required M1053 false P72
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1,0],[-2,2,1,-2,0,0,-2,0],[-3,3,0,-2,0,0,-2,0],[0,0,0,0,1,0,0,0],[-2,2,0,-2,0,1,-2,0],[-2,2,0,-2,0,0,-1,0],[-3,3,0,-3,0,0,-2,1],[-3,3,0,-3,0,0,-2,0]] (target:=M1052) (by rfl) n1052
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1067 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,6,-2,-6),(0,0,0,0,0,8,-2,-6)]
theorem n1067 : R M1067 G := by
  apply branch u v required M1067 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[-2,0,1,0,-2,2,-2],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[4,0,0,0,4,-4,3]] (target:=M1065) (by rfl) n1065
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
def M1094 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,10)]
theorem n1094 : R M1094 G := by
  apply branch u v required M1094 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1,1],[1,0,0,1,0,0,-1,1],[1,0,-1,2,0,0,-1,1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,1,-1,0,0,1,0],[1,0,-1,1,0,0,-1,1]] (target:=M1093) (by rfl) n1093
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M1095 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-8)]
theorem n1095 : R M1095 G := by
  exact symmetry u v required M1095 M934 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n934
def M1121 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1121 : R M1121 G := by
  apply branch u v required M1121 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[-1,0,-1,1,0,1,-1],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[2,0,2,0,0,-2,1]] (target:=M1117) (by rfl) n1117
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M1127 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n1127 : R M1127 G := by
  apply branch u v required M1127 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,27,0,0,-27,27,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,9,0,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,1,-1],[1,0,1,0,1,-1,0,1,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,0,0,0,1,-1,0,2,-1],[-1,0,0,0,-1,1,0,-1,1]] (target:=M1093) (by rfl) n1093
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,-9,0,0,0,-9,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,-27,0,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,0,27,0,0,27,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,2,-1] (by decide +kernel) (by rfl)
def M1164 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,2,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1164 : R M1164 G := by
  apply branch u v required M1164 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,0,1],[-1,0,2,-1,0,-1,0,1],[-1,0,1,0,0,-1,0,1],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,0,0,1],[-1,0,1,-1,0,-1,1,1],[0,0,0,0,0,0,0,1],[-2,0,2,-2,0,-2,1,2]] (target:=M1163) (by rfl) n1163
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,-1,2,0] (by decide +kernel) (by rfl)
def M1206 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n1206 : R M1206 G := by
  apply branch u v required M1206 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M1185) (by rfl) n1185
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1202) (by rfl) n1202
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1205) (by rfl) n1205
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M1246 : List V := [(1,0,0,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n1246 : R M1246 G := by
  apply branch u v required M1246 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1220) (by rfl) n1220
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1235) (by rfl) n1235
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1244) (by rfl) n1244
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M1255 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n1255 : R M1255 G := by
  apply branch u v required M1255 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-2,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,0,-1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M682) (by rfl) n682
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1254) (by rfl) n1254
def M1266 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n1266 : R M1266 G := by
  apply branch u v required M1266 false P28
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,0,0,0],[1,0,1,0,-1,1,0],[1,0,1,0,-1,0,1],[2,0,2,0,-2,0,1]] (target:=M632) (by rfl) n632
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-1,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,-1,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1263) (by rfl) n1263
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1317 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,6,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n1317 : R M1317 G := by
  apply branch u v required M1317 false P72
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,0,0],[-3,3,-2,0,0,-3,1,0],[-2,2,-2,1,0,-2,0,0],[0,0,0,0,1,0,0,0],[-2,2,-2,0,0,-1,0,0],[-2,2,-2,0,0,-2,1,0],[-3,3,-3,0,0,-3,1,1],[-3,3,-3,0,0,-3,1,0]] (target:=M1316) (by rfl) n1316
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-1,0] (by decide +kernel) (by rfl)
def M1331 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1331 : R M1331 G := by
  exact symmetry u v required M1331 M1093 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-4,0,0,3],[-1,0,1,0,-2,0,0,1],[-1,1,0,0,-3,0,0,2],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-2,0,0,1],[0,0,0,0,-2,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,0,3]] (by rfl) n1093
def M1352 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n1352 : R M1352 G := by
  apply branch u v required M1352 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,0,4,-4,0,0],[1,0,1,0,1,-1,0,0],[3,0,0,1,3,-3,0,0],[0,0,0,0,1,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[4,0,0,0,4,-4,0,1],[5,0,0,0,5,-5,0,1]] (target:=M1350) (by rfl) n1350
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-4,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,-5,-1,6,0,0,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M1368 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1368 : R M1368 G := by
  apply branch u v required M1368 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,1,-1,1,0,0,0],[1,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,-1,1,1,0,0],[1,0,0,-1,1,0,1,0],[1,0,0,-1,1,0,0,1],[1,0,0,-1,1,0,0,0]] (target:=M1367) (by rfl) n1367
def M1416 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n1416 : R M1416 G := by
  exact symmetry u v required M1416 M1163 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-4,0,0,2],[-1,1,0,0,-2,0,0,1],[-1,0,0,1,-1,0,0,1],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-1,1,0,0],[0,0,0,0,-5,0,0,2]] (by rfl) n1163
def M1428 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,0,10)]
theorem n1428 : R M1428 G := by
  apply branch u v required M1428 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,4,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,1,-1,0,0,0],[0,0,0,0,0,0,0,1]] (target:=M1427) (by rfl) n1427
def M1448 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n1448 : R M1448 G := by
  apply branch u v required M1448 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1,-1,0],[1,0,0,1,0,1,-1,0],[1,0,-1,2,0,1,-1,0],[0,0,0,0,1,0,0,0],[1,0,-1,1,0,2,-1,0],[1,0,-1,1,0,1,0,0],[2,0,-2,2,0,2,-1,1],[2,0,-2,2,0,2,-1,0]] (target:=M1446) (by rfl) n1446
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M1490 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,4)]
theorem n1490 : R M1490 G := by
  apply branch u v required M1490 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0,0],[0,0,1,0,0,0,0,0],[1,0,0,0,1,0,0,0],[1,0,0,-1,2,0,0,0],[1,0,0,-1,1,1,0,0],[1,0,0,-1,1,0,1,0],[0,0,0,0,0,0,0,1],[2,0,0,-2,2,0,1,0]] (target:=M1489) (by rfl) n1489
def M1505 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,10)]
theorem n1505 : R M1505 G := by
  apply branch u v required M1505 false P78
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,-1,0,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,1,0,0,0,1,0,0],[-1,-1,0,0,0,-1,0,1]] (target:=M1502) (by rfl) n1502
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,-2,0] (by decide +kernel) (by rfl)
def M1529 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,2,-2,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1529 : R M1529 G := by
  apply branch u v required M1529 false P79
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M1528) (by rfl) n1528
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M1539 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,0,2,2),(0,0,0,0,2,2,2,0),(0,0,0,0,0,4,2,0),(0,0,0,0,0,0,4,2)]
theorem n1539 : R M1539 G := by
  apply branch u v required M1539 false P28
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,0,3,-3,1,1],[0,0,1,0,0,0,0,0],[1,0,0,1,1,-1,0,0],[2,0,0,0,3,-2,1,0],[1,0,0,0,1,0,0,0],[1,0,0,0,1,-1,1,0],[2,0,0,0,2,-2,1,1],[4,0,0,0,4,-4,2,1]] (target:=M1537) (by rfl) n1537
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,0,1] (by decide +kernel) (by rfl)
def M1555 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,-1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,6)]
theorem n1555 : R M1555 G := by
  apply branch u v required M1555 false P41
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,1,0,0,1],[-1,1,0,0,0,0,1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M1553) (by rfl) n1553
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,0,1,0] (by decide +kernel) (by rfl)
#print axioms n38
end Sun34.PaperC.Five
