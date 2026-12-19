import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M7676 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7676 : R M7676 G := by
  apply branch u v required M7676 false P12
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,1],[2,-2,1,0,2,1,0,2],[1,-1,0,1,1,0,0,1],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,1],[0,0,0,0,0,0,1,0],[2,-2,0,0,2,1,0,2],[0,0,0,0,0,0,0,1]] (target:=M7675) (by rfl) n7675
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M7678 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n7678 : R M7678 G := by
  exact symmetry u v required M7678 M202 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,-1,0,2,0],[-1,0,1,0,0,0,0],[-1,1,0,-1,0,1,0],[0,0,0,-1,0,1,0],[0,0,0,-1,0,1,1],[0,0,0,-1,1,1,0],[0,0,0,-2,0,3,0]] (by rfl) n202
def M7729 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,-8),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,2)]
theorem n7729 : R M7729 G := by
  apply branch u v required M7729 false P53
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0,0],[1,0,0,0,1,1,0,0],[1,0,-1,1,1,1,0,0],[1,0,-1,0,2,1,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,1,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,1,0,0]] (target:=M7277) (by rfl) n7277
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
def M7754 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,2)]
theorem n7754 : R M7754 G := by
  apply branch u v required M7754 false P26
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1,-1],[-1,1,1,-1,0,0,-1,-1],[-2,2,0,-1,0,0,-2,-1],[-1,1,0,-1,1,0,-1,-1],[-1,1,0,-1,0,1,-1,-1],[-2,2,0,-2,0,0,-1,-1],[-1,1,0,-1,0,0,-1,0],[-2,2,0,-2,0,0,-2,-1]] (target:=M7752) (by rfl) n7752
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M7797 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n7797 : R M7797 G := by
  apply branch u v required M7797 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,-1],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,0,-1],[-1,0,0,-1,1,1,0,-1],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,1,-1],[-1,0,0,-1,0,1,0,0],[-1,0,0,-1,0,1,0,-1]] (target:=M7795) (by rfl) n7795
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M7800 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n7800 : R M7800 G := by
  exact symmetry u v required M7800 M1945 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,0],[-1,1,0,0,-1,0,1,0],[-1,0,0,1,-3,0,3,-1],[-1,0,1,0,-4,0,4,-1],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,1,3,0],[0,0,0,0,-5,0,4,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n1945
def M7816 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7816 : R M7816 G := by
  apply branch u v required M7816 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,0,0,2,0,0,-1],[1,-1,0,0,1,1,0,-1],[1,-1,0,0,1,0,1,-1],[2,-2,0,0,2,0,1,-1],[2,-2,0,0,2,0,1,-2]] (target:=M7815) (by rfl) n7815
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M7855 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n7855 : R M7855 G := by
  exact symmetry u v required M7855 M762 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,-2,2,0,0],[-1,0,1,-1,1,0,0],[-1,1,0,-3,2,0,0],[0,0,0,-3,2,0,0],[0,0,0,-3,2,1,0],[0,0,0,-3,2,0,1],[0,0,0,-4,3,0,0]] (by rfl) n762
def M7858 : List V := [(1,0,0,0,0,-4,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-6,0,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n7858 : R M7858 G := by
  apply branch u v required M7858 false P27
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,-1],[-1,0,1,-1,0,1,0,-1],[-1,0,0,0,0,1,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M7857) (by rfl) n7857
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M7899 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n7899 : R M7899 G := by
  exact symmetry u v required M7899 M1367 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,3,-3],[0,1,0,0,0,0,4,-4],[0,0,0,1,0,0,2,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,2,-2],[0,0,0,0,0,1,2,-2],[0,0,0,0,0,0,4,-3],[0,0,0,0,0,0,5,-4]] (by rfl) n1367
def M7907 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,0,-4,0,0),(0,0,0,0,4,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n7907 : R M7907 G := by
  exact symmetry u v required M7907 M640 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,0,0,1],[-1,0,1,0,0,0,1],[-1,0,0,1,1,0,0],[-1,1,0,0,0,0,2],[0,0,0,0,-1,0,2],[0,0,0,0,-1,1,2],[0,0,0,0,-1,0,3]] (by rfl) n640
def M7921 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,4,0,-10),(0,0,0,0,2,4,0,-10),(0,0,0,0,0,6,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n7921 : R M7921 G := by
  apply branch u v required M7921 false P32
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,-1,0],[0,0,1,0,0,0,0,0],[-3,-3,0,1,0,3,-2,0],[-2,-2,0,0,1,2,-2,0],[-2,-2,0,0,0,3,-2,0],[-2,-2,0,0,0,2,-1,0],[-3,-3,0,0,0,3,-2,1],[-3,-3,0,0,0,3,-2,0]] (target:=M7920) (by rfl) n7920
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M7976 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7976 : R M7976 G := by
  apply branch u v required M7976 false P77
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,0,-1],[1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[1,1,0,0,0,0,-1],[2,2,0,0,-1,1,-2],[2,2,0,0,-1,0,-1],[2,2,0,0,-1,0,-2]] (target:=M7961) (by rfl) n7961
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7971) (by rfl) n7971
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[-2,2,-2,0,1,0,0],[-2,2,-2,0,0,1,0],[-1,1,-1,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M7972) (by rfl) n7972
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-2,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
def M8005 : List V := [(1,0,0,0,0,-4,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,-6,0,0),(0,0,0,1,0,-2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n8005 : R M8005 G := by
  apply branch u v required M8005 false P24
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,-1,0],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,-1,0],[-1,0,0,-1,1,1,-1,0],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,-1,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M8004) (by rfl) n8004
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M8006 : List V := [(1,0,0,0,0,4,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n8006 : R M8006 G := by
  exact symmetry u v required M8006 M368 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,-2,2,0,0],[-1,0,1,-3,2,0,0],[-1,1,0,-1,1,0,0],[0,0,0,-3,2,0,0],[0,0,0,-3,2,0,1],[0,0,0,-3,2,1,0],[0,0,0,-4,3,0,0]] (by rfl) n368
def M8037 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-4,0,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,0,-2,0,0),(0,0,0,0,4,2,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n8037 : R M8037 G := by
  exact symmetry u v required M8037 M144 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,0,1,0],[-1,0,0,1,0,2,0],[-1,0,1,0,0,1,0],[-1,1,0,0,1,0,0],[0,0,0,0,-1,2,0],[0,0,0,0,-1,2,1],[0,0,0,0,-1,3,0]] (by rfl) n144
def M8064 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,2)]
theorem n8064 : R M8064 G := by
  apply branch u v required M8064 false P27
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0,-1],[-3,3,1,-3,0,0,0,-1],[-2,2,0,-1,0,0,0,-1],[-1,1,0,-1,1,0,0,-1],[-2,2,0,-2,0,1,0,-1],[-2,2,0,-2,0,0,1,-1],[-1,1,0,-1,0,0,0,0],[-3,3,0,-3,0,0,0,-1]] (target:=M901) (by rfl) n901
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M8066 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n8066 : R M8066 G := by
  exact symmetry u v required M8066 M1163 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0]] (by rfl) n1163
def M8087 : List V := [(1,0,0,0,0,0,10,-4),(0,1,0,0,0,0,12,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,14,-6)]
theorem n8087 : R M8087 G := by
  apply branch u v required M8087 false P43
  apply ten
  · exact castRows u v required _ [[-4,-3,0,0,0,4,0,1],[-2,-2,1,0,0,2,0,0],[-5,-5,0,1,0,5,0,2],[-3,-3,0,0,1,3,0,1],[-3,-3,0,0,0,4,0,1],[-3,-3,0,0,0,3,1,1],[-2,-2,0,0,0,2,0,1],[-7,-7,0,0,0,7,0,3]] (target:=M2636) (by rfl) n2636
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,1,0,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,2,-1] (by decide +kernel) (by rfl)
def M8099 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,0),(0,0,0,0,2,2,2,-2),(0,0,0,0,0,4,2,-2),(0,0,0,0,0,0,4,-2)]
theorem n8099 : R M8099 G := by
  apply branch u v required M8099 false P27
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,-3,0,3,0,1,-2],[1,0,0,0,1,0,0,-1],[2,0,-2,1,2,0,1,-2],[1,0,-1,0,2,0,0,-1],[1,0,-1,0,1,1,0,-1],[1,0,-1,0,1,0,1,-1],[2,0,-2,0,2,0,1,-1],[4,0,-4,0,4,0,2,-3]] (target:=M2177) (by rfl) n2177
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M8119 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n8119 : R M8119 G := by
  exact symmetry u v required M8119 M762 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,-2,0,2,0],[-1,1,0,-1,0,1,0],[-1,0,1,-3,0,2,0],[0,0,0,-3,0,2,0],[0,0,0,-3,1,2,0],[0,0,0,-3,0,2,1],[0,0,0,-4,0,3,0]] (by rfl) n762
def M8131 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,2),(0,0,0,0,0,0,10,2)]
theorem n8131 : R M8131 G := by
  apply branch u v required M8131 false P81
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1,0],[0,0,1,0,0,0,0,0],[1,0,-1,1,1,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,0,0,0],[1,0,-1,0,1,0,-1,1],[-1,0,1,0,-1,0,1,0]] (target:=M8130) (by rfl) n8130
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M8144 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,-2)]
theorem n8144 : R M8144 G := by
  apply branch u v required M8144 false P25
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,0,2,-2,0,1],[3,0,1,0,3,-3,0,2],[1,0,0,1,1,-1,0,0],[0,0,0,0,1,0,0,0],[2,0,0,0,2,-1,0,1],[0,0,0,0,0,0,1,0],[1,0,0,0,1,-1,0,1],[4,0,0,0,4,-4,0,3]] (target:=M8143) (by rfl) n8143
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M8159 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n8159 : R M8159 G := by
  apply branch u v required M8159 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,0],[-1,-1,0,0,1,1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M8153) (by rfl) n8153
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[2,0,0,0,2,-1,1],[2,0,0,0,2,-1,0]] (target:=M8157) (by rfl) n8157
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,-1],[0,0,1,0,0,0,0],[-1,1,-1,1,0,-1,-1],[0,0,0,0,1,0,0],[-1,1,-1,0,0,0,-1],[-2,2,-2,0,0,-1,-1],[-2,2,-2,0,0,-1,-2]] (target:=M8157) (by rfl) n8157
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,-1,1,1,0,-1],[-1,0,1,0,0,0,1],[1,0,-1,0,1,1,-1],[1,0,-1,0,1,0,0],[1,0,-1,0,1,0,-1]] (target:=M8158) (by rfl) n8158
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8162 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,-2,2),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n8162 : R M8162 G := by
  apply branch u v required M8162 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,-1],[0,0,1,0,0,0,0],[1,-1,1,1,0,0,-1],[-1,1,-1,0,1,-1,1],[1,-1,1,0,0,1,-1],[2,-2,2,0,0,1,-1],[2,-2,2,0,0,1,-2]] (target:=M8160) (by rfl) n8160
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,0,1,-1,0],[-1,0,0,1,0,0,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-1,1],[2,0,0,-2,2,-1,0]] (target:=M8160) (by rfl) n8160
def M8184 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n8184 : R M8184 G := by
  apply branch u v required M8184 false P48
  apply ten
  · exact castRows u v required _ [[1,2,0,0,-1,-1,0],[0,0,1,0,0,0,0],[1,1,0,1,-1,-1,0],[1,1,0,0,0,-1,0],[2,2,0,0,-1,-1,0],[2,2,0,0,-1,-2,1],[2,2,0,0,-1,-2,0]] (target:=M8169) (by rfl) n8169
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,0],[-2,2,0,-2,1,0,0],[-1,1,0,-1,0,1,0],[-2,2,0,-2,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M8174) (by rfl) n8174
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M8182) (by rfl) n8182
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M8199 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n8199 : R M8199 G := by
  apply branch u v required M8199 false P28
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,-1,-11,0,0,11,0,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [11,-1,0,11,0,-11,11,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,-1,0,0,-7,7,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [13,-14,13,0,0,0,0,3,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [19,-20,0,19,0,0,19,-11,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0,0,-1],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,0,0,-1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0,1,-1],[1,-1,0,0,1,0,0,0,1]] (target:=M8198) (by rfl) n8198
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-2,1,0] (by decide +kernel) (by rfl)
def M8242 : List V := [(1,0,0,0,0,0,-4,0),(0,1,0,0,0,0,-6,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n8242 : R M8242 G := by
  apply branch u v required M8242 false P74
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,0,-1],[-1,0,1,1,-1,1,0,-1],[-1,0,0,2,-1,1,0,-1],[-1,0,0,1,0,1,0,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,1,-1,1,0,-1],[0,0,0,0,0,0,0,1]] (target:=M7527) (by rfl) n7527
def M8267 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-18),(0,0,0,0,0,0,2,-10)]
theorem n8267 : R M8267 G := by
  apply branch u v required M8267 false P86
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,-1,0,2,0,0,-1,0],[1,-1,0,1,1,0,-1,0],[1,-1,0,1,0,1,-1,0],[2,-2,0,2,0,0,-1,0],[1,-1,0,1,0,0,-1,1],[1,-1,0,1,0,0,-1,0]] (target:=M8266) (by rfl) n8266
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M8283 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n8283 : R M8283 G := by
  apply branch u v required M8283 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,-9,0,0,9,-9,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,-1,0,1,-1],[1,0,0,1,1,-1,0,1,-1],[1,0,0,1,0,0,0,1,-1],[1,0,0,1,0,-1,1,1,-1],[0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,1,0,-1,1]] (target:=M7752) (by rfl) n7752
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,0,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2,1] (by decide +kernel) (by rfl)
def M8290 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n8290 : R M8290 G := by
  apply branch u v required M8290 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,1,1,-1,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,0,0],[2,0,0,0,2,-1,0],[0,0,0,0,0,0,1]] (target:=M8287) (by rfl) n8287
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,-1,0],[0,0,1,0,0,0,0],[1,0,0,0,1,-1,0],[1,0,0,-1,2,-1,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-1,0],[0,0,0,0,0,0,1]] (target:=M8289) (by rfl) n8289
def M8298 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n8298 : R M8298 G := by
  apply branch u v required M8298 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,-1,1],[-1,0,1,-1,0,-1,0]] (target:=M8297) (by rfl) n8297
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M8323 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,6,-8),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-8),(0,0,0,0,0,0,8,-10)]
theorem n8323 : R M8323 G := by
  apply branch u v required M8323 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,0],[-3,0,1,0,-3,0,0,2],[-2,0,0,1,-2,0,0,1],[-1,0,0,0,0,0,0,0],[-3,0,0,0,-3,1,0,2],[-2,0,0,0,-2,0,1,1],[-1,0,0,0,-1,0,0,1],[-4,0,0,0,-4,0,0,3]] (target:=M8322) (by rfl) n8322
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
def M8360 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,12,-2),(0,0,0,0,2,0,8,-2),(0,0,0,0,0,2,8,-2),(0,0,0,0,0,0,14,-2)]
theorem n8360 : R M8360 G := by
  apply branch u v required M8360 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,0,-3,3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[5,1,0,-5,5,0,0,-4],[2,0,1,-2,2,0,0,-2],[4,0,0,-3,4,0,0,-3],[3,0,0,-3,4,0,0,-3],[2,0,0,-2,2,1,0,-2],[2,0,0,-2,2,0,1,-2],[3,0,0,-3,3,0,0,-2],[7,0,0,-7,7,0,0,-5]] (target:=M2177) (by rfl) n2177
def M8377 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,6,-4)]
theorem n8377 : R M8377 G := by
  apply branch u v required M8377 false P42
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,0,0],[0,0,1,0,0,0,0,0],[2,-2,2,1,0,0,0,1],[1,-1,1,0,1,0,0,0],[2,-2,2,0,0,1,0,1],[2,-2,2,0,0,0,1,1],[1,-1,1,0,0,0,0,1],[3,-3,3,0,0,0,0,2]] (target:=M2671) (by rfl) n2671
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
def M8386 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-6)]
theorem n8386 : R M8386 G := by
  apply branch u v required M8386 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,0,-1,0],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,0,-1,0],[-1,1,-1,0,0,1,-1,0],[-1,1,-1,0,0,0,0,0],[-1,1,-1,0,0,0,-1,1],[-1,1,-1,0,0,0,-1,0]] (target:=M8385) (by rfl) n8385
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2] (by decide +kernel) (by rfl)
def M8394 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,4,0,2),(0,0,0,0,2,4,0,2),(0,0,0,0,0,6,0,2),(0,0,0,0,0,0,2,2)]
theorem n8394 : R M8394 G := by
  apply branch u v required M8394 false P76
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,-2,1,2],[0,0,1,0,0,0,0,0],[-3,0,0,-2,0,-3,2,3],[-1,0,0,-1,1,-1,0,1],[-1,0,0,-1,0,0,0,1],[-1,0,0,-1,0,-1,1,1],[0,0,0,0,0,0,0,1],[-3,0,0,-3,0,-3,2,3]] (target:=M2636) (by rfl) n2636
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8405 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n8405 : R M8405 G := by
  apply branch u v required M8405 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[2,0,1,0,2,-2,0],[0,0,0,1,0,0,0],[1,0,0,0,2,-1,0],[2,0,0,0,2,-1,0],[2,0,0,0,2,-2,1],[3,0,0,0,3,-3,1]] (target:=M8403) (by rfl) n8403
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M8425 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,-2)]
theorem n8425 : R M8425 G := by
  apply branch u v required M8425 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,0,1],[0,0,1,0,0,0,0,0],[3,-3,3,1,0,0,0,2],[1,-1,1,0,1,0,0,0],[2,-2,2,0,0,1,0,1],[2,-2,2,0,0,0,1,1],[1,-1,1,0,0,0,0,1],[4,-4,4,0,0,0,0,3]] (target:=M2636) (by rfl) n2636
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M8431 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-8)]
theorem n8431 : R M8431 G := by
  exact symmetry u v required M8431 M1452 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,1,0,0,0,1],[0,0,0,0,1,0,-1],[0,0,0,0,0,1,-1],[0,0,0,0,0,0,-1]] (by rfl) n1452
def M8441 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,18),(0,0,0,0,0,0,0,20)]
theorem n8441 : R M8441 G := by
  apply branch u v required M8441 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,9,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-9,12] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M7815) (by rfl) n7815
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
def M8478 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,4,0,0,0),(0,0,0,0,6,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0)]
theorem n8478 : R M8478 G := by
  exact symmetry u v required M8478 M1771 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,0,0,1],[-1,0,1,0,-1,0,1],[-1,1,0,0,0,0,0],[-1,0,0,1,-1,0,1],[0,0,0,0,-1,0,1],[0,0,0,0,-1,0,2],[0,0,0,0,-1,1,0]] (by rfl) n1771
def M8489 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n8489 : R M8489 G := by
  exact symmetry u v required M8489 M1446 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,-1],[-1,0,1,0,-2,2,0,-1],[-1,0,0,1,-4,4,0,-2],[-1,1,0,0,-1,1,0,0],[0,0,0,0,-3,2,0,-1],[0,0,0,0,-3,2,1,-1],[0,0,0,0,-5,4,0,-2],[0,0,0,0,-5,5,0,-3]] (by rfl) n1446
def M8534 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,-8),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8534 : R M8534 G := by
  apply branch u v required M8534 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0,0],[-1,0,1,-1,0,0,0,0],[-1,0,0,0,0,0,0,0],[-1,0,0,-1,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,-1,0,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,0,-1,0,0,0,0]] (target:=M7421) (by rfl) n7421
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M8541 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,10,-6)]
theorem n8541 : R M8541 G := by
  apply branch u v required M8541 false P17
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,2,-2,0],[0,0,1,0,0,0,0,0],[1,0,0,0,1,1,-1,0],[1,0,0,-1,2,1,-1,0],[1,0,0,-1,1,2,-1,0],[2,0,0,-2,2,2,-1,0],[3,0,0,-3,3,3,-3,1],[1,0,0,-1,1,1,-1,0]] (target:=M8130) (by rfl) n8130
def M8552 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n8552 : R M8552 G := by
  apply branch u v required M8552 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-51,-1,-51,0,0,51,-51,21,-36] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,-1],[-1,0,0,-1,1,1,0,0,-1],[-1,0,0,-1,0,2,0,0,-1],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,1,-1],[1,0,0,1,0,-1,0,0,1]] (target:=M8551) (by rfl) n8551
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[-1,1,0,0,-1,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,0,0,-1,0,0,1,0],[1,-1,0,0,1,0,0,0,0]] (target:=M8551) (by rfl) n8551
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
def M8580 : List V := [(1,0,0,0,0,6,0,-6),(0,1,0,0,0,8,0,-8),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,10,0,-12),(0,0,0,0,0,0,2,-2)]
theorem n8580 : R M8580 G := by
  apply branch u v required M8580 false P40
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,-3,0,0],[4,0,1,4,0,-4,0,0],[2,0,0,3,0,-2,0,0],[0,0,0,0,1,0,0,0],[3,0,0,3,0,-2,0,0],[6,0,0,6,0,-6,1,0],[1,0,0,1,0,-1,0,1],[1,0,0,1,0,-1,0,0]] (target:=M7857) (by rfl) n7857
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,0,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,0,0] (by decide +kernel) (by rfl)
def M8601 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,4,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n8601 : R M8601 G := by
  apply branch u v required M8601 false P80
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,1,0,2],[-2,2,1,0,-2,1,0,1],[-5,5,0,1,-5,2,0,3],[-1,1,0,0,0,0,0,0],[-3,3,0,0,-3,2,0,2],[-6,6,0,0,-6,3,1,4],[-4,4,0,0,-4,2,0,3],[-6,6,0,0,-6,3,0,4]] (target:=M8600) (by rfl) n8600
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,2,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
#print axioms n7676
end Sun34.PaperC.Five
