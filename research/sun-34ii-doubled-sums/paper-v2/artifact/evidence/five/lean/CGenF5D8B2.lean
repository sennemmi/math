import CGenF5Level7
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M7771 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,0,-2)]
theorem n7771 : R M7771 G := by
  apply branch u v required M7771 false P54
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[1,1,1,0,-1],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M7687) (by rfl) n7687
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7718) (by rfl) n7718
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7749) (by rfl) n7749
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7769) (by rfl) n7769
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
def M7829 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,4,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7829 : R M7829 G := by
  apply branch u v required M7829 false P39
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,-1,0,0,1,-1],[1,1,0,0,0,1],[0,0,0,0,0,1]] (target:=M7818) (by rfl) n7818
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M7825) (by rfl) n7825
  · exact castRows u v required _ [[1,0,1,0,0,-1],[0,0,1,0,0,0],[1,-1,1,1,0,-1],[2,-2,2,0,1,-2],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M7826) (by rfl) n7826
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M7818) (by rfl) n7818
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
def M7833 : List V := [(1,0,0,0,0,0,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n7833 : R M7833 G := by
  exact symmetry u v required M7833 M582 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n582
def M7915 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n7915 : R M7915 G := by
  apply branch u v required M7915 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[-1,0,-1,0,0],[0,0,0,0,1]] (target:=M7835) (by rfl) n7835
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M7515) (by rfl) n7515
  · exact castRows u v required _ [[1,0,1,0,-1],[0,0,1,0,0],[1,-1,1,1,-1],[-1,1,-1,0,1],[0,0,0,0,1]] (target:=M7872) (by rfl) n7872
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M7913) (by rfl) n7913
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M8044 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,0,0,2,-2)]
theorem n8044 : R M8044 G := by
  apply branch u v required M8044 false P16
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7930) (by rfl) n7930
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,0],[0,0,0,0,1]] (target:=M7977) (by rfl) n7977
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,-1],[1,-1,1,1,-1],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M8009) (by rfl) n8009
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8043) (by rfl) n8043
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
def M8104 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n8104 : R M8104 G := by
  apply branch u v required M8104 false P18
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8070) (by rfl) n8070
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,1],[0,0,0,0,1]] (target:=M8092) (by rfl) n8092
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M8103) (by rfl) n8103
def M8216 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,0,4,-2,0,-2)]
theorem n8216 : R M8216 G := by
  apply branch u v required M8216 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,-1],[0,0,1,0,0],[-1,1,-1,1,-1],[-1,1,-1,0,0],[-2,2,-2,0,-1]] (target:=M8146) (by rfl) n8146
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8190) (by rfl) n8190
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,-1],[0,0,0,0,1]] (target:=M8213) (by rfl) n8213
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
def M8227 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,0,0,2,-2)]
theorem n8227 : R M8227 G := by
  apply branch u v required M8227 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[0,0,0,0,0,1]] (target:=M8224) (by rfl) n8224
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,1],[-1,1,0,0,0,1],[-1,1,0,-1,1,1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M8225) (by rfl) n8225
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M8230 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,-4,2,-2)]
theorem n8230 : R M8230 G := by
  exact symmetry u v required M8230 M3948 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n3948
def M8294 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,2,-2,0),(0,0,0,0,4,-4,2,-2)]
theorem n8294 : R M8294 G := by
  apply branch u v required M8294 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,1,0,0],[-1,1,0,0,0,0],[1,-1,0,1,1,0],[-2,2,0,-2,0,1],[-1,1,0,-1,0,0]] (target:=M8286) (by rfl) n8286
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,-1,0,1,1,0],[-1,1,0,0,0,0],[1,-1,0,0,1,1],[-1,1,0,0,-1,0]] (target:=M8290) (by rfl) n8290
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,-1,2,0,-1],[-1,0,1,-1,1,1],[1,0,-1,1,0,0],[-1,0,1,-1,0,1]] (target:=M8290) (by rfl) n8290
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,2,0,-1,1],[1,0,-1,1,1,-1],[-1,0,1,0,0,1],[2,0,-2,0,2,-1],[1,0,-1,0,1,-1]] (target:=M8293) (by rfl) n8293
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M8311 : List V := [(1,0,0,0,0,4,-4,2),(0,1,0,0,0,6,-6,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,10,-12,4),(0,0,0,0,2,-4,4,-2)]
theorem n8311 : R M8311 G := by
  apply branch u v required M8311 false P21
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0],[-3,0,1,-3,0,0],[-1,0,0,0,0,0],[-5,0,0,-5,1,0],[2,0,0,2,0,1],[1,0,0,1,0,0]] (target:=M8298) (by rfl) n8298
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0],[-3,3,-2,0,0,0],[-1,1,-1,1,0,0],[-6,6,-6,0,1,0],[2,-2,2,0,0,1],[-1,1,-1,0,0,0]] (target:=M8300) (by rfl) n8300
  · exact castRows u v required _ [[2,-1,0,2,0,0],[3,-3,1,3,0,0],[1,-1,0,2,0,0],[5,-5,0,5,1,0],[-2,2,0,-2,0,1],[-1,1,0,-1,0,0]] (target:=M8310) (by rfl) n8310
  · exact castRows u v required _ [[-2,3,0,0,-2,-2],[-3,3,1,0,-3,-3],[-1,1,0,1,-1,-1],[-5,5,0,0,-4,-5],[2,-2,0,0,2,3],[1,-1,0,0,1,1]] (target:=M8298) (by rfl) n8298
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
def M8408 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n8408 : R M8408 G := by
  apply branch u v required M8408 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,1,0],[-1,0,0,0,0],[0,0,0,0,1],[1,0,0,1,0]] (target:=M5010) (by rfl) n5010
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[0,0,0,1,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8381) (by rfl) n8381
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M8397) (by rfl) n8397
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,0,1,0],[1,0,-1,1,-1],[0,0,0,0,1]] (target:=M8092) (by rfl) n8092
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M8407) (by rfl) n8407
def M8464 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,-2,0)]
theorem n8464 : R M8464 G := by
  apply branch u v required M8464 false P14
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M8452) (by rfl) n8452
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M8462) (by rfl) n8462
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,1] (by decide +kernel) (by rfl)
def M8508 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-4,2)]
theorem n8508 : R M8508 G := by
  apply branch u v required M8508 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,-1,0,0,0]] (target:=M8497) (by rfl) n8497
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,-1,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,1,-1,0,0,0]] (target:=M8507) (by rfl) n8507
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,-1]] (target:=M8497) (by rfl) n8497
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,0,0,1,-1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,-1,1,-1]] (target:=M8380) (by rfl) n8380
def M8561 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,-2,2,2)]
theorem n8561 : R M8561 G := by
  apply branch u v required M8561 false P16
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M8435) (by rfl) n8435
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,-1],[-1,0,0,1,-1],[-1,0,0,0,0],[-1,0,0,0,-1]] (target:=M8518) (by rfl) n8518
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[1,-1,0,2,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M8546) (by rfl) n8546
  · exact castRows u v required _ [[1,0,0,0,1],[1,-1,1,0,1],[1,-1,0,1,1],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M8558) (by rfl) n8558
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
def M8702 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,-2,-2,4,2)]
theorem n8702 : R M8702 G := by
  apply branch u v required M8702 false P34
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M8605) (by rfl) n8605
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,1,1],[1,0,0,1,0]] (target:=M8648) (by rfl) n8648
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[-2,2,0,-2,1],[1,-1,0,1,0]] (target:=M8676) (by rfl) n8676
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M8701) (by rfl) n8701
def M8737 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,-2,2),(0,0,1,0,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,2)]
theorem n8737 : R M8737 G := by
  apply branch u v required M8737 false P8
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,-1],[-1,-1,0,1,0,-1],[0,0,0,0,1,0],[-1,-1,0,0,0,0],[-1,-1,0,0,0,-1]] (target:=M4270) (by rfl) n4270
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[-1,0,-1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8734) (by rfl) n8734
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,0,1],[0,0,0,1,0,0],[-1,1,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M8736) (by rfl) n8736
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,0,0],[1,0,-1,1,0,0],[0,0,0,0,1,0],[1,0,-1,0,0,1],[1,0,-1,0,0,0]] (target:=M4270) (by rfl) n4270
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M8817 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-2,0,0)]
theorem n8817 : R M8817 G := by
  apply branch u v required M8817 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8784) (by rfl) n8784
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8815) (by rfl) n8815
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8092) (by rfl) n8092
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
def M8864 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,4,-2)]
theorem n8864 : R M8864 G := by
  apply branch u v required M8864 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[1,-1,1,1,0],[1,-1,1,0,1],[-1,1,-1,0,0]] (target:=M8846) (by rfl) n8846
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M8862) (by rfl) n8862
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1],[0,0,1,0,0],[-1,0,0,2,-1],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M8863) (by rfl) n8863
def M8891 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,8,-4),(0,0,0,0,2,0,-4,2)]
theorem n8891 : R M8891 G := by
  apply branch u v required M8891 false P17
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[1,0,1,1,0,0],[1,0,1,0,1,0],[0,0,0,0,0,1],[1,0,1,0,0,0]] (target:=M8883) (by rfl) n8883
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[-1,1,0,-1,1,0],[0,0,0,0,0,1],[-1,1,0,-1,0,0]] (target:=M8886) (by rfl) n8886
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[-1,0,1,-1,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,0]] (target:=M8890) (by rfl) n8890
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,1,-1,-1],[-1,0,1,0,0,-1],[0,0,0,0,0,1],[-1,0,1,0,-1,-1]] (target:=M8886) (by rfl) n8886
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
def M8918 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,8,-4),(0,0,0,0,2,0,-4,2)]
theorem n8918 : R M8918 G := by
  apply branch u v required M8918 false P13
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M8897) (by rfl) n8897
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M8900) (by rfl) n8900
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,1],[-1,0,1,-1,1,1],[0,0,0,0,0,1],[-1,0,1,-1,0,1]] (target:=M8900) (by rfl) n8900
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,1,-1,1],[-1,0,1,0,0,1],[0,0,0,0,0,1],[-1,0,1,0,-1,1]] (target:=M8917) (by rfl) n8917
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M8969 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,-4,2),(0,0,0,1,2,2,-2,0),(0,0,0,0,0,4,-6,2)]
theorem n8969 : R M8969 G := by
  apply branch u v required M8969 false P22
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[0,0,1,0,0,0],[-1,-1,0,1,0,0],[-1,-1,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M8958) (by rfl) n8958
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[1,-1,1,1,0,-1],[1,-1,1,0,1,-1],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M8964) (by rfl) n8964
  · exact castRows u v required _ [[1,0,0,1,0,0],[0,0,1,0,0,0],[1,-1,0,2,0,-1],[1,-1,0,1,1,-1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M8967) (by rfl) n8967
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[-1,0,0,2,-1,-1],[-1,0,0,1,0,-1],[1,0,0,-1,1,1],[0,0,0,0,0,1]] (target:=M8964) (by rfl) n8964
def M9115 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,4,-2,0,-2)]
theorem n9115 : R M9115 G := by
  exact symmetry u v required M9115 M7035 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n7035
def M9125 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-4,2,4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,-4,0,2)]
theorem n9125 : R M9125 G := by
  apply branch u v required M9125 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M9122) (by rfl) n9122
  · exact castRows u v required _ [[2,-1,0,0,2,0],[0,0,1,0,0,0],[-2,2,0,1,-2,0],[1,-1,0,0,2,0],[-2,2,0,0,-2,1],[-1,1,0,0,-1,0]] (target:=M9123) (by rfl) n9123
  · exact castRows u v required _ [[2,1,-2,2,0,-2],[0,0,1,0,0,0],[-2,0,2,-1,0,2],[1,0,-1,1,1,-1],[-2,0,2,-2,0,3],[-1,0,1,-1,0,1]] (target:=M9123) (by rfl) n9123
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[1,0,-1,1,1,-1],[0,0,0,0,1,0],[1,0,-1,0,1,0],[1,0,-1,0,1,-1]] (target:=M9124) (by rfl) n9124
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M9244 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,2,0,-2,2),(0,0,0,0,0,2,0,-2)]
theorem n9244 : R M9244 G := by
  exact symmetry u v required M9244 M4557 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,0,1,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n4557
def M9342 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,4),(0,0,0,0,0,0,2,-2)]
theorem n9342 : R M9342 G := by
  apply branch u v required M9342 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,0],[0,0,0,0,1]] (target:=M9304) (by rfl) n9304
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,1],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M9333) (by rfl) n9333
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[0,0,0,0,1]] (target:=M9335) (by rfl) n9335
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M9341) (by rfl) n9341
def M9450 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,-2,2,0,2)]
theorem n9450 : R M9450 G := by
  apply branch u v required M9450 false P35
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,1,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M9370) (by rfl) n9370
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M9396) (by rfl) n9396
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,-1],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M9425) (by rfl) n9425
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M9449) (by rfl) n9449
def M9567 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,2,0,-2),(0,0,0,1,2,4,0,-4),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n9567 : R M9567 G := by
  apply branch u v required M9567 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,0],[0,0,1,0,0,0,0],[1,0,-1,1,1,-1,0],[1,0,-1,0,2,-1,0],[1,0,-1,0,1,0,0],[2,0,-2,0,2,-1,0],[0,0,0,0,0,0,1]] (target:=M9566) (by rfl) n9566
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M9646 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,0,2,-2,0,0)]
theorem n9646 : R M9646 G := by
  apply branch u v required M9646 false P29
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,1,0,1,-1],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M9598) (by rfl) n9598
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M9625) (by rfl) n9625
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M9644) (by rfl) n9644
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M9747 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,2),(0,0,0,0,0,2,-2,0)]
theorem n9747 : R M9747 G := by
  exact symmetry u v required M9747 M7769 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,0],[-1,1,0,0,0],[-1,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (by rfl) n7769
def M9861 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,2,0)]
theorem n9861 : R M9861 G := by
  apply branch u v required M9861 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-1,-1,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]] (target:=M9769) (by rfl) n9769
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,1,-1],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M9782) (by rfl) n9782
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,-1,1,1,0],[1,-1,1,0,1],[-1,1,-1,0,0]] (target:=M9782) (by rfl) n9782
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M9804) (by rfl) n9804
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M9810) (by rfl) n9810
  · exact castRows u v required _ [[1,1,-1,0,1],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M9839) (by rfl) n9839
  · exact castRows u v required _ [[-1,1,0,1,-1],[-1,0,1,1,-1],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M9860) (by rfl) n9860
def M9897 : List V := [(1,0,0,0,0,-4,4,2),(0,1,0,0,0,-6,4,4),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-6,6,2),(0,0,0,0,2,4,-4,-2)]
theorem n9897 : R M9897 G := by
  apply branch u v required M9897 false P18
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M9887) (by rfl) n9887
  · exact castRows u v required _ [[2,-1,2,0,0,2],[3,-3,4,0,0,3],[1,-1,1,1,0,1],[3,-3,3,0,1,3],[-2,2,-2,0,0,-1],[1,-1,1,0,0,1]] (target:=M9895) (by rfl) n9895
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M10011 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,0,4),(0,0,0,0,0,0,2,-2)]
theorem n10011 : R M10011 G := by
  apply branch u v required M10011 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,0],[0,0,0,0,1]] (target:=M9946) (by rfl) n9946
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M9782) (by rfl) n9782
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,-1],[1,-1,1,1,-1],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M9981) (by rfl) n9981
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M10010) (by rfl) n10010
def M10081 : List V := [(1,0,0,0,0,-4,6,0),(0,1,0,0,0,-6,6,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-2,4,0),(0,0,0,0,2,4,-6,0)]
theorem n10081 : R M10081 G := by
  apply branch u v required M10081 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1],[-1,0,2,0,-1,1],[0,0,0,1,0,0],[-1,0,1,0,0,1],[2,0,-2,0,2,-1],[1,0,-1,0,1,-1]] (target:=M10072) (by rfl) n10072
  · exact castRows u v required _ [[2,1,0,-2,2,0],[3,0,1,-3,3,0],[1,0,0,0,1,0],[1,0,0,-1,2,0],[-2,0,0,2,-2,1],[1,0,0,-1,1,0]] (target:=M10080) (by rfl) n10080
def M10099 : List V := [(1,0,0,0,0,0,0,2),(0,1,-1,0,0,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n10099 : R M10099 G := by
  exact symmetry u v required M10099 M2573 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,1,0,0],[0,-1,0,0,-1],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2573
def M10155 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,-2,-2,2)]
theorem n10155 : R M10155 G := by
  apply branch u v required M10155 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[1,-1,1,0,0,1],[1,-1,1,0,0,0]] (target:=M10133) (by rfl) n10133
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M10137) (by rfl) n10137
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[1,0,0,-1,1,-1]] (target:=M10154) (by rfl) n10154
def M10228 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,6,-6,2),(0,0,0,1,0,6,-4,0),(0,0,0,0,2,4,-8,2),(0,0,0,0,0,8,-10,2)]
theorem n10228 : R M10228 G := by
  apply branch u v required M10228 false P17
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,2,0,0,0,-1],[-1,0,0,0,0,0,0],[1,0,1,1,0,0,-1],[1,0,1,0,1,0,-1],[2,0,2,0,0,1,-1],[1,0,1,0,0,0,0],[4,0,4,0,0,0,-1]] (target:=M10224) (by rfl) n10224
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,-2,0,0,0],[-1,0,2,-1,0,0,0],[-3,0,3,-2,0,0,0],[1,0,-1,1,1,0,-1],[-2,0,2,-2,0,1,0],[-3,0,3,-3,0,0,1],[-4,0,4,-4,0,0,1]] (target:=M10227) (by rfl) n10227
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
def M10312 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,4,-2,0,0)]
theorem n10312 : R M10312 G := by
  apply branch u v required M10312 false P67
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-2,0,-2,0,1],[1,0,1,0,0]] (target:=M10269) (by rfl) n10269
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,1,1],[1,0,0,1,0]] (target:=M10293) (by rfl) n10293
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[1,-1,1,0,1],[1,-1,1,0,0]] (target:=M10309) (by rfl) n10309
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M10293) (by rfl) n10293
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M10430 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,-2,2,2,0),(0,0,0,1,2,2,0,-2)]
theorem n10430 : R M10430 G := by
  apply branch u v required M10430 false P45
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,1,0,1,0],[0,0,0,0,1],[1,1,0,0,0]] (target:=M10370) (by rfl) n10370
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,1,1],[0,0,0,0,1],[1,0,0,0,1]] (target:=M10405) (by rfl) n10405
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M10427) (by rfl) n10427
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,1],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M10370) (by rfl) n10370
def M10487 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,4,4,-6),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,6,8,-12),(0,0,0,0,2,-2,-4,4)]
theorem n10487 : R M10487 G := by
  apply branch u v required M10487 false P14
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,3,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,1],[1,0,0,0,1,0]] (target:=M10480) (by rfl) n10480
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,1],[2,0,-1,2,0,2],[1,0,-1,2,0,1],[3,0,-3,3,1,3],[-1,0,1,-1,0,0],[-1,0,1,-1,0,-1]] (target:=M10482) (by rfl) n10482
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,1],[1,0,0,-1,1,0],[1,0,0,-1,1,-1]] (target:=M10486) (by rfl) n10486
def M10550 : List V := [(1,0,0,0,0,-2,4,0),(0,1,0,0,0,-4,8,-2),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-6,12,-4),(0,0,0,0,2,2,-4,0)]
theorem n10550 : R M10550 G := by
  apply branch u v required M10550 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0],[-1,0,1,0,-1,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[0,0,0,0,0,1],[-1,0,0,0,-1,0]] (target:=M10540) (by rfl) n10540
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-2,2,0,0,-1,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M10542) (by rfl) n10542
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[-2,0,1,2,-2,0],[-1,0,0,2,-1,0],[-3,0,0,3,-2,0],[1,0,0,-1,1,1],[-1,0,0,1,-1,0]] (target:=M10549) (by rfl) n10549
def M10612 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,-2,0,2),(0,0,1,-1,0,-4,2,2),(0,0,0,0,2,-2,0,0)]
theorem n10612 : R M10612 G := by
  apply branch u v required M10612 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,1],[-1,0,0,1,1],[-1,0,0,0,1],[0,0,0,0,1]] (target:=M10601) (by rfl) n10601
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,0],[1,0,0,0,0],[1,0,0,-1,1],[1,0,0,-1,0]] (target:=M10611) (by rfl) n10611
def M10651 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,6,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n10651 : R M10651 G := by
  apply branch u v required M10651 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0],[-2,0,1,-2,0,0],[-1,0,0,0,0,0],[-3,0,0,-3,1,0],[1,0,0,1,0,0],[0,0,0,0,0,1]] (target:=M6449) (by rfl) n6449
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0],[2,0,-1,2,0,0],[1,0,-1,2,0,0],[3,0,-3,3,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M10650) (by rfl) n10650
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M10694 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2)]
theorem n10694 : R M10694 G := by
  apply branch u v required M10694 false P21
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M10692) (by rfl) n10692
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M10693) (by rfl) n10693
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M10695 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,4),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n10695 : R M10695 G := by
  exact symmetry u v required M10695 M2320 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,1],[0,0,-1,0,1],[0,1,0,0,2],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2320
def M10763 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,4,-4,2,-2)]
theorem n10763 : R M10763 G := by
  exact symmetry u v required M10763 M10345 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n10345
def M10809 : List V := [(1,0,0,0,0,0,-2,4),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n10809 : R M10809 G := by
  apply branch u v required M10809 false P22
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10804) (by rfl) n10804
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10806) (by rfl) n10806
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M10808) (by rfl) n10808
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-3,2,-2,2] (by decide +kernel) (by rfl)
def M10920 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n10920 : R M10920 G := by
  exact symmetry u v required M10920 M4961 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n4961
#print axioms n7771
end Sun34.PaperC.Five
