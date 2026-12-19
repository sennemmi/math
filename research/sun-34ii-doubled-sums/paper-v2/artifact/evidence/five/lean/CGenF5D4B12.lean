import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M11307 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,8,0)]
theorem n11307 : R M11307 G := by
  exact symmetry u v required M11307 M4976 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,3,-2],[-1,1,0,0,1,-1],[-1,0,1,0,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,-1],[0,0,0,0,4,-3]] (by rfl) n4976
#print axioms n11307
end Sun34.PaperC.Five
