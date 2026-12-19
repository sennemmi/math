import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M9506 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,2,0,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,4,0,-10),(0,0,0,0,0,0,2,0)]
theorem n9506 : R M9506 G := by
  apply branch u v required M9506 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,-4,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,2,-1,-2,2,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[2,0,0,-1,2,0,-1,2],[1,0,0,-1,2,0,-1,1],[2,0,0,-2,2,1,-1,2],[1,0,0,-1,1,0,0,1],[0,0,0,0,0,0,0,1],[2,0,0,-2,2,0,-1,2]] (target:=M9505) (by rfl) n9505
def M9524 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n9524 : R M9524 G := by
  apply branch u v required M9524 false P31
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,-1,0,0,1,0,1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9523) (by rfl) n9523
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M9557 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,-8),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-10)]
theorem n9557 : R M9557 G := by
  apply branch u v required M9557 false P14
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,1,0,1,0,1,-1],[1,-1,1,0,0,1,1,-1],[1,-1,1,0,0,0,2,-1],[1,-1,1,0,0,0,1,0],[2,-2,2,0,0,0,2,-1]] (target:=M5867) (by rfl) n5867
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M9634 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,0,10)]
theorem n9634 : R M9634 G := by
  apply branch u v required M9634 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,4,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,-1,1,0,0,0,0],[0,0,0,0,0,0,0,1]] (target:=M9633) (by rfl) n9633
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M9651 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,8)]
theorem n9651 : R M9651 G := by
  exact symmetry u v required M9651 M368 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,-2,0,0,2],[-1,1,0,-3,0,0,2],[-1,0,1,-1,0,0,1],[0,0,0,-3,0,0,2],[0,0,0,-3,1,0,2],[0,0,0,-3,0,1,2],[0,0,0,-4,0,0,3]] (by rfl) n368
def M9658 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,4,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9658 : R M9658 G := by
  exact symmetry u v required M9658 M132 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,-1,0,0,2],[-1,0,1,0,0,0,0],[-1,1,0,-1,0,0,1],[0,0,0,-1,0,0,1],[0,0,0,-1,0,1,1],[0,0,0,-1,1,0,1],[0,0,0,-2,0,0,3]] (by rfl) n132
def M9662 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9662 : R M9662 G := by
  apply branch u v required M9662 false P21
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0,1],[1,-1,1,1,0,0,0,1],[0,0,0,1,0,0,0,0],[2,-2,0,2,1,1,0,2],[1,-1,0,1,0,1,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[2,-2,0,2,0,1,0,2]] (target:=M9661) (by rfl) n9661
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
def M9668 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n9668 : R M9668 G := by
  exact symmetry u v required M9668 M379 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-1,0,1],[-1,1,0,0,-1,0,2],[-1,0,1,0,-1,0,0],[-1,0,0,1,-2,0,2],[0,0,0,0,-1,0,2],[0,0,0,0,-1,1,2],[0,0,0,0,-1,0,3]] (by rfl) n379
def M9722 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2)]
theorem n9722 : R M9722 G := by
  apply branch u v required M9722 false P52
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,-1,1,0,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,-1,1,-1,0,1]] (target:=M9721) (by rfl) n9721
def M9735 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-8),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-4)]
theorem n9735 : R M9735 G := by
  apply branch u v required M9735 false P21
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,0,-1,0,0,0],[-1,1,0,0,-1,-1,1,0],[-1,1,0,0,-1,-1,0,1],[-1,1,0,0,-1,-1,0,0]] (target:=M9734) (by rfl) n9734
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,-4,0,4] (by decide +kernel) (by rfl)
def M9765 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n9765 : R M9765 G := by
  apply branch u v required M9765 false P76
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,1,-1]] (target:=M9603) (by rfl) n9603
  · exact castRows u v required _ [[1,1,0,0,1,0,0],[0,0,1,0,0,0,0],[1,0,0,1,1,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,0],[1,0,0,0,1,0,1],[2,0,0,0,2,0,1]] (target:=M9619) (by rfl) n9619
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
def M9768 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n9768 : R M9768 G := by
  apply branch u v required M9768 false P96
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,-1],[0,0,1,0,0,0,0],[1,0,1,1,0,1,-1],[2,0,2,0,1,2,-1],[-1,0,-1,0,0,0,0],[-1,0,-1,0,0,-1,1],[-2,0,-2,0,0,-2,1]] (target:=M9766) (by rfl) n9766
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,0,0]] (target:=M9767) (by rfl) n9767
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M9776 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,4,0,-10),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,0,-10),(0,0,0,0,0,6,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n9776 : R M9776 G := by
  apply branch u v required M9776 false P30
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[-3,-3,1,0,0,3,-2,0],[-2,-2,0,1,0,2,-2,0],[0,0,0,0,1,0,0,0],[-2,-2,0,0,0,3,-2,0],[-2,-2,0,0,0,2,-1,0],[-3,-3,0,0,0,3,-2,1],[-3,-3,0,0,0,3,-2,0]] (target:=M9774) (by rfl) n9774
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
def M9793 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,6,-2)]
theorem n9793 : R M9793 G := by
  apply branch u v required M9793 false P9
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0,0],[-2,0,1,-2,0,0,0,0],[-1,0,0,0,0,0,0,0],[-1,0,0,-1,1,0,0,0],[-1,0,0,-1,0,1,0,0],[-3,0,0,-3,0,0,1,1],[-2,0,0,-2,0,0,0,1],[-3,0,0,-3,0,0,0,1]] (target:=M9734) (by rfl) n9734
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M9806 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n9806 : R M9806 G := by
  exact symmetry u v required M9806 M9175 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,1],[0,0,0,0,1,-2],[0,0,0,0,0,-1]] (by rfl) n9175
def M9815 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n9815 : R M9815 G := by
  apply branch u v required M9815 false P105
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,-3,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,0,0,1],[2,0,1,2,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,0,1,1,0,0,0],[0,0,0,0,0,1,0,0],[2,0,0,2,0,0,1,0],[2,0,0,2,0,0,0,1],[3,0,0,3,0,0,0,1]] (target:=M9734) (by rfl) n9734
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,0,-2] (by decide +kernel) (by rfl)
def M9829 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8)]
theorem n9829 : R M9829 G := by
  apply branch u v required M9829 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,-2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,0,1]] (target:=M9827) (by rfl) n9827
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,0]] (target:=M9828) (by rfl) n9828
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,-3,0] (by decide +kernel) (by rfl)
def M9834 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,6,-2)]
theorem n9834 : R M9834 G := by
  apply branch u v required M9834 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-2,0,3,-2,0,0,0,-2],[-3,0,3,-2,0,0,0,-2],[-1,0,1,-1,1,0,0,-1],[-3,0,3,-3,0,1,0,-2],[-2,0,2,-2,0,0,1,-2],[-2,0,2,-2,0,0,0,-1],[-3,0,3,-3,0,0,0,-2]] (target:=M6487) (by rfl) n6487
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M9846 : List V := [(1,0,0,0,0,0,4,-4),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-8),(0,0,0,0,0,0,6,-8)]
theorem n9846 : R M9846 G := by
  apply branch u v required M9846 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,-2,0],[-1,1,0,0,0,0,-1,0],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,-1,0],[-1,1,-1,0,0,1,-1,0],[-2,2,-2,0,0,0,-1,0],[-2,2,-2,0,0,0,-2,1],[-3,3,-3,0,0,0,-3,1]] (target:=M9845) (by rfl) n9845
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M9851 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,2,6,-6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8)]
theorem n9851 : R M9851 G := by
  apply branch u v required M9851 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[-1,-1,1,0,0,0,0],[-1,-1,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,0,1],[1,1,0,0,0,0,0]] (target:=M9153) (by rfl) n9153
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,-1],[1,0,0,1,0,0,0],[2,0,0,2,0,0,-1]] (target:=M9828) (by rfl) n9828
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,0],[0,0,1,0,0,0,0],[1,-1,0,1,1,1,-1],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0],[-1,1,0,0,-1,-1,1],[-2,2,0,0,-2,-2,1]] (target:=M9828) (by rfl) n9828
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,0],[1,0,1,-1,1,1,0],[1,0,0,0,1,1,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,-1,1,1,1],[-1,0,0,1,-1,-1,0]] (target:=M9153) (by rfl) n9153
def M9855 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-6)]
theorem n9855 : R M9855 G := by
  apply branch u v required M9855 false P116
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,-2,2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,-1,0],[-3,0,1,3,-3,0,-3,0],[-2,0,0,3,-2,0,-2,0],[0,0,0,0,1,0,0,0],[-2,0,0,2,-2,1,-2,0],[-3,0,0,3,-3,0,-2,0],[-3,0,0,3,-3,0,-3,1],[-1,0,0,1,-1,0,-1,0]] (target:=M9854) (by rfl) n9854
def M9869 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n9869 : R M9869 G := by
  apply branch u v required M9869 false P33
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,-1,0,0,1,1,-1,1],[0,0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0,1],[-1,-1,0,0,0,1,-1,2],[-1,-1,0,0,0,1,-1,1]] (target:=M9868) (by rfl) n9868
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M9878 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-10)]
theorem n9878 : R M9878 G := by
  apply branch u v required M9878 false P30
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[-1,-1,1,0,0,1,-1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,-1,0,0,0,1,0,0],[-1,-1,0,0,0,1,-1,1],[-1,-1,0,0,0,1,-1,0]] (target:=M9876) (by rfl) n9876
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M9912 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,0)]
theorem n9912 : R M9912 G := by
  apply branch u v required M9912 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,0],[-1,0,1,0,-1,0,0,0],[-1,0,0,1,-1,0,0,0],[-1,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,0,-1,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M9911) (by rfl) n9911
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M9917 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,10,-6)]
theorem n9917 : R M9917 G := by
  apply branch u v required M9917 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,2,-2,0],[0,0,1,0,0,0,0,0],[-1,0,0,2,-1,1,-1,0],[-1,0,0,1,0,1,-1,0],[-1,0,0,1,-1,2,-1,0],[-2,0,0,2,-2,2,-1,0],[-3,0,0,3,-3,3,-3,1],[-1,0,0,1,-1,1,-1,0]] (target:=M9868) (by rfl) n9868
def M9965 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,6,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n9965 : R M9965 G := by
  exact symmetry u v required M9965 M558 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,-2,2,0,0],[-1,0,1,-3,2,0,0],[-1,1,0,-1,1,0,0],[0,0,0,-3,2,0,0],[0,0,0,-3,2,1,0],[0,0,0,-3,2,0,1],[0,0,0,-4,3,0,0]] (by rfl) n558
def M9969 : List V := [(1,0,0,0,0,-4,0,0),(0,1,0,0,0,-6,0,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n9969 : R M9969 G := by
  apply branch u v required M9969 false P27
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1,0],[-1,0,0,0,0,1,-1,0],[-1,0,-1,1,0,1,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,-1,0,0,1,-1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M9968) (by rfl) n9968
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,2] (by decide +kernel) (by rfl)
def M10005 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,0),(0,0,0,0,4,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n10005 : R M10005 G := by
  exact symmetry u v required M10005 M211 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,0,0,1],[-1,0,1,0,0,0,2],[-1,0,0,1,1,0,0],[-1,1,0,0,0,0,1],[0,0,0,0,-1,0,2],[0,0,0,0,-1,1,2],[0,0,0,0,-1,0,3]] (by rfl) n211
def M10036 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n10036 : R M10036 G := by
  exact symmetry u v required M10036 M5129 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,2,-2],[0,0,0,1,0,1,-1],[0,0,1,0,0,3,-2],[0,1,0,0,0,4,-3],[0,0,0,0,1,-2,1],[0,0,0,0,0,-3,2],[0,0,0,0,0,-1,1]] (by rfl) n5129
def M10087 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n10087 : R M10087 G := by
  apply branch u v required M10087 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-1],[0,0,1,0,0,0,0,0,0],[1,0,1,1,0,-1,1,0,-1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-1],[1,0,1,0,0,-1,1,1,-1],[-1,0,-1,0,0,1,-1,0,1]] (target:=M10086) (by rfl) n10086
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,-1,0,-21,0,21,0,-21,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-1,0,0,21,-21,0,0,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-8,7,0,0,0,7,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,6,0,-7,0,0,0,-7,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,20,0,0,-21,0,0,0,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-4,6] (by decide +kernel) (by rfl)
def M10114 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n10114 : R M10114 G := by
  exact symmetry u v required M10114 M397 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,0,-1,0,1,1],[-1,1,0,0,-2,0,2,1],[-1,0,1,0,-3,0,3,2],[-1,0,0,1,-4,0,4,3],[0,0,0,0,-5,0,4,4],[0,0,0,0,-5,1,4,4],[0,0,0,0,-5,0,5,4],[0,0,0,0,-1,0,0,1]] (by rfl) n397
def M10127 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n10127 : R M10127 G := by
  apply branch u v required M10127 false P59
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,0,0],[-1,0,1,1,-1,0,0,0],[0,0,0,1,0,0,0,0],[-3,0,0,3,-2,0,0,1],[-1,0,0,1,-1,1,0,0],[-2,0,0,2,-2,0,1,0],[-2,0,0,2,-2,0,0,1],[-3,0,0,3,-3,0,0,1]] (target:=M10126) (by rfl) n10126
def M10173 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n10173 : R M10173 G := by
  exact symmetry u v required M10173 M1367 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,-1,0],[-1,0,0,1,-4,4,-2,0],[-1,0,1,0,-2,2,-1,0],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-3,2,-1,0],[0,0,0,0,-3,2,-1,1],[0,0,0,0,-5,4,-2,0],[0,0,0,0,-5,5,-3,0]] (by rfl) n1367
def M10178 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-8),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,6,-10)]
theorem n10178 : R M10178 G := by
  apply branch u v required M10178 false P13
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,0,0,2,0,2,-1],[1,-1,1,0,1,0,1,-1],[1,-1,0,1,1,0,1,-1],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,1,-1],[2,-2,0,0,2,0,3,-1],[1,-1,0,0,1,0,1,0],[3,-3,0,0,3,0,3,-1]] (target:=M10177) (by rfl) n10177
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,2,1] (by decide +kernel) (by rfl)
def M10212 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,8,0,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,10,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n10212 : R M10212 G := by
  apply branch u v required M10212 false P37
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,-1],[1,-1,0,0,1,0,1,-1],[1,-1,0,0,1,0,0,0],[1,-1,0,0,1,0,0,-1]] (target:=M10211) (by rfl) n10211
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M10215 : List V := [(1,0,0,0,0,6,0,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,0,2),(0,0,0,1,0,2,0,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,8,0,2),(0,0,0,0,0,0,2,-2)]
theorem n10215 : R M10215 G := by
  apply branch u v required M10215 false P61
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,-2,0,0,3,3,0,-3],[1,-1,1,0,1,1,0,-1],[2,-2,0,1,2,2,0,-2],[1,-1,0,0,2,1,0,-1],[1,-1,0,0,1,2,0,-1],[3,-3,0,0,3,3,1,-3],[4,-4,0,0,4,4,1,-3],[4,-4,0,0,4,4,1,-4]] (target:=M10214) (by rfl) n10214
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
def M10243 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,6),(0,0,0,0,0,0,0,10)]
theorem n10243 : R M10243 G := by
  apply branch u v required M10243 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,6,0,0,6,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,6,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,0,-12,0,0,-6,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-13,0,12,0,0,-12,-6,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,0,0,-6,0,6,-3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,-1,2,0,-1,0,-1,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M9380) (by rfl) n9380
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-6,0,6,-6,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-6,6,0,0,6,-3] (by decide +kernel) (by rfl)
def M10290 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,20,-12),(0,0,1,0,0,0,14,-8),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,16,-10),(0,0,0,0,0,2,12,-8),(0,0,0,0,0,0,24,-14)]
theorem n10290 : R M10290 G := by
  apply branch u v required M10290 false P66
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,-3,0,4,0,4,0,-4],[10,-10,1,10,0,10,0,-10],[7,-7,0,8,0,7,0,-7],[2,-2,0,2,1,2,0,-2],[8,-8,0,8,0,9,0,-8],[6,-6,0,6,0,6,1,-6],[11,-11,0,11,0,11,0,-10],[12,-12,0,12,0,12,0,-11]] (target:=M10289) (by rfl) n10289
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,-4,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,-2] (by decide +kernel) (by rfl)
def M10305 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,6,-4)]
theorem n10305 : R M10305 G := by
  apply branch u v required M10305 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1,-1],[-1,1,0,0,0,0,1,-1],[-2,2,-2,1,0,0,2,-1],[-2,2,-2,0,1,0,2,-1],[-2,2,-2,0,0,1,2,-1],[0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,1,0],[-3,3,-3,0,0,0,3,-1]] (target:=M9437) (by rfl) n9437
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M10317 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,-2)]
theorem n10317 : R M10317 G := by
  apply branch u v required M10317 false P23
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,1,-1,0,0,-1,1],[-1,0,0,0,0,0,-1,1],[0,0,0,0,1,0,0,0],[-1,0,0,-1,0,1,-1,1],[-1,0,0,-1,0,0,0,1],[-1,0,0,-1,0,0,-1,2],[-1,0,0,-1,0,0,-1,1]] (target:=M9854) (by rfl) n9854
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M10319 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,2,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n10319 : R M10319 G := by
  apply branch u v required M10319 false P23
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,-3,0,3,1,0,-2],[2,0,-1,0,2,1,0,-2],[1,0,-1,1,1,0,0,-1],[2,0,-2,0,3,1,0,-2],[1,0,-1,0,1,1,0,-1],[0,0,0,0,0,0,1,0],[2,0,-2,0,2,1,0,-1],[4,0,-4,0,4,2,0,-3]] (target:=M10318) (by rfl) n10318
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,-1,1,1] (by decide +kernel) (by rfl)
def M10336 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n10336 : R M10336 G := by
  apply branch u v required M10336 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-1],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,0,1,0,1,-1,1,0,-1],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-1],[1,0,1,0,0,-1,1,1,-1],[-1,0,-1,0,0,1,-1,0,1]] (target:=M9661) (by rfl) n9661
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-1,0,21,0,-21,0,0,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-1,0,0,7,-7,0,7,-7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-8,7,0,0,0,7,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,20,0,-21,0,0,0,0,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-22,0,0,21,0,0,21,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,4,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,4,-6] (by decide +kernel) (by rfl)
def M10359 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,4),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,4,2)]
theorem n10359 : R M10359 G := by
  apply branch u v required M10359 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,1,-1,1,1,-1,-1],[-1,0,1,-1,0,2,-1,-1],[-2,0,2,-2,0,2,-1,-1],[-1,0,1,-1,0,1,-1,0],[-2,0,2,-2,0,2,-2,-1]] (target:=M10126) (by rfl) n10126
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
def M10362 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,-2),(0,0,1,0,2,0,0,-2),(0,0,0,1,2,0,0,-4),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n10362 : R M10362 G := by
  apply branch u v required M10362 false P75
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,0,0],[-2,2,1,0,-2,-1,0,0],[-1,1,0,1,-1,-1,0,0],[-1,1,0,0,0,-1,0,0],[-1,1,0,0,-1,0,0,0],[0,0,0,0,0,0,1,0],[-2,2,0,0,-2,-1,0,1],[-2,2,0,0,-2,-1,0,0]] (target:=M10361) (by rfl) n10361
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M10381 : List V := [(1,0,0,0,0,0,12,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,14,2),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,16,2)]
theorem n10381 : R M10381 G := by
  apply branch u v required M10381 false P83
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-6,1,-6,0,0,0,0,3],[-4,0,-3,0,0,0,0,2],[-3,0,-3,1,0,0,0,1],[-2,0,-2,0,1,0,0,1],[-2,0,-2,0,0,1,0,1],[-4,0,-4,0,0,0,1,2],[-3,0,-3,0,0,0,0,2],[-8,0,-8,0,0,0,0,5]] (target:=M10378) (by rfl) n10378
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,-2,3] (by decide +kernel) (by rfl)
def M10398 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,8,2,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,10,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n10398 : R M10398 G := by
  apply branch u v required M10398 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,8,0,0,-6,-4,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,0,0,24,0,-14,12,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,4,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-25,0,24,0,0,-14,-12,24] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-17,0,0,16,0,-6,8,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,-1,2,0,-1,0,-1,1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0,1,-1],[0,0,0,0,0,0,0,0,1]] (target:=M10211) (by rfl) n10211
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,12,0,-12,12,-2,-6,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,-2,2] (by decide +kernel) (by rfl)
def M10412 : List V := [(1,0,0,0,0,0,4,-6),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,6,-10)]
theorem n10412 : R M10412 G := by
  apply branch u v required M10412 false P59
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1,-1],[-2,0,-1,0,0,0,2,-1],[0,0,0,1,0,0,0,0],[-3,0,-3,0,1,0,3,-1],[-2,0,-2,0,0,1,2,-1],[-1,0,-1,0,0,0,2,-1],[-1,0,-1,0,0,0,1,0],[-3,0,-3,0,0,0,3,-1]] (target:=M10411) (by rfl) n10411
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M10421 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n10421 : R M10421 G := by
  apply branch u v required M10421 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [11,-1,11,0,0,-11,11,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,-1,0,-7,0,7,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,-1,0,0,-11,11,0,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [19,-20,19,0,0,0,19,-11,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0,0,-1],[-1,1,1,-1,0,0,0,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0,1,-1],[1,-1,0,1,0,0,0,0,1]] (target:=M10420) (by rfl) n10420
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [13,-14,0,0,13,0,0,3,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,0,-1] (by decide +kernel) (by rfl)
#print axioms n9506
end Sun34.PaperC.Five
