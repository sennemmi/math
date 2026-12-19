import CGenF5Level13
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5117 : List V := [(1,0,0,0,2,0,0,0),(0,0,0,1,0,0,0,2)]
theorem n5117 : R M5117 G := by
  exact symmetry u v required M5117 M5116 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0],[0,1]] (by rfl) n5116
def M9024 : List V := [(1,0,0,0,2,0,0,0),(0,0,0,1,2,-2,0,2)]
theorem n9024 : R M9024 G := by
  exact symmetry u v required M9024 M9023 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0],[0,1]] (by rfl) n9023
#print axioms n5117
end Sun34.PaperC.Five
