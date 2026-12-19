import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M10449 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,-14)]
theorem n10449 : R M10449 G := by
  apply branch u v required M10449 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,2,0,0,-1,1,0],[0,0,0,1,0,0,0,0],[1,0,1,0,1,-1,1,0],[1,0,1,0,0,0,1,0],[-1,0,-1,0,0,1,0,0],[2,0,2,0,0,-2,2,1],[1,0,1,0,0,-1,1,0]] (target:=M10446) (by rfl) n10446
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,0,-1],[0,0,0,1,0,0,0,0],[1,-1,0,1,1,0,0,-1],[1,-1,0,1,0,1,0,-1],[-1,1,0,-1,0,0,1,1],[2,-2,0,2,0,0,0,-1],[1,-1,0,1,0,0,0,-1]] (target:=M10446) (by rfl) n10446
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M10496 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,6,-6),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,10,-8)]
theorem n10496 : R M10496 G := by
  apply branch u v required M10496 false P35
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1,0],[-3,3,-2,0,0,0,3,0],[-2,2,-2,1,0,0,2,0],[-1,1,-1,0,1,0,1,0],[-3,3,-3,0,0,1,3,0],[-2,2,-2,0,0,0,3,0],[-4,4,-4,0,0,0,4,1],[-1,1,-1,0,0,0,1,0]] (target:=M9854) (by rfl) n9854
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,0,1] (by decide +kernel) (by rfl)
def M10517 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n10517 : R M10517 G := by
  exact symmetry u v required M10517 M1945 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-1,0,1,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-4,0,3,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-5,1,3,0],[0,0,0,0,-5,0,4,0]] (by rfl) n1945
def M10526 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,2,0,4,-4),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-2,0)]
theorem n10526 : R M10526 G := by
  apply branch u v required M10526 false P9
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[-1,0,0,-1,1,0,0],[1,0,0,1,0,0,0],[2,0,0,2,0,-1,1],[2,0,0,2,0,-1,0]] (target:=M9828) (by rfl) n9828
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1],[0,0,1,0,0,0,0],[-1,1,0,1,-1,-1,1],[-1,1,0,0,0,-1,1],[1,-1,0,0,1,1,-1],[2,-2,0,0,2,1,-1],[2,-2,0,0,2,1,-2]] (target:=M9828) (by rfl) n9828
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,1,0] (by decide +kernel) (by rfl)
def M10547 : List V := [(1,0,0,0,0,0,4,-6),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,6,-10)]
theorem n10547 : R M10547 G := by
  apply branch u v required M10547 false P91
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1,-1],[-2,0,3,-2,0,0,-2,-1],[0,0,0,1,0,0,0,0],[-3,0,3,-3,1,0,-3,-1],[-2,0,2,-2,0,1,-2,-1],[-3,0,3,-3,0,0,-2,-1],[-1,0,1,-1,0,0,-1,0],[-3,0,3,-3,0,0,-3,-1]] (target:=M10411) (by rfl) n10411
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M10556 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,0,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,6,-4,0),(0,0,0,0,0,0,0,2)]
theorem n10556 : R M10556 G := by
  apply branch u v required M10556 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,1],[2,-2,1,0,2,0,1,2],[1,-1,0,1,1,0,0,1],[0,0,0,0,1,0,0,0],[2,-2,0,0,2,1,1,2],[1,-1,0,0,1,0,1,1],[3,-3,0,0,3,0,2,3],[0,0,0,0,0,0,0,1]] (target:=M10420) (by rfl) n10420
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,1] (by decide +kernel) (by rfl)
def M10559 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,6,0,-4),(0,0,0,0,0,0,2,0)]
theorem n10559 : R M10559 G := by
  apply branch u v required M10559 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0,0],[-2,0,1,-2,0,0,1,0],[-1,0,0,0,0,0,0,0],[-3,0,0,-3,1,0,2,0],[-2,0,0,-2,0,1,1,0],[-1,0,0,-1,0,0,1,0],[0,0,0,0,0,0,0,1],[-3,0,0,-3,0,0,2,0]] (target:=M10558) (by rfl) n10558
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M10586 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,0,10)]
theorem n10586 : R M10586 G := by
  apply branch u v required M10586 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,-4,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-8,0,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,0,1],[0,0,0,0,0,0,0,1]] (target:=M10584) (by rfl) n10584
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-8,0,8,-8,8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M10604 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,12,-2)]
theorem n10604 : R M10604 G := by
  apply branch u v required M10604 false P41
  apply ten
  · exact castRows u v required _ [[3,4,0,0,0,-3,0,0],[4,4,1,0,0,-4,0,0],[2,2,0,1,0,-2,0,0],[1,1,0,0,1,-1,0,0],[3,3,0,0,0,-2,0,0],[3,3,0,0,0,-3,1,0],[5,5,0,0,0,-5,0,1],[6,6,0,0,0,-6,0,1]] (target:=M1367) (by rfl) n1367
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,-2,2] (by decide +kernel) (by rfl)
def M10607 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,4,-2),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n10607 : R M10607 G := by
  apply branch u v required M10607 false P41
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,-3,0,0,0,-2,2],[-2,2,-1,0,0,0,-1,1],[-1,1,-1,1,0,0,-1,0],[-5,5,-5,0,1,0,-3,3],[-3,3,-3,0,0,1,-2,2],[-3,3,-3,0,0,0,-1,2],[-4,4,-4,0,0,0,-2,3],[-6,6,-6,0,0,0,-3,4]] (target:=M2601) (by rfl) n2601
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-1,1] (by decide +kernel) (by rfl)
def M10616 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,12,-2)]
theorem n10616 : R M10616 G := by
  apply branch u v required M10616 false P81
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,-3,3,0,0,0],[4,0,1,-4,4,0,0,0],[2,0,0,-1,2,0,0,0],[1,0,0,-1,2,0,0,0],[3,0,0,-3,3,1,0,0],[6,0,0,-6,6,0,1,1],[5,0,0,-5,5,0,0,1],[6,0,0,-6,6,0,0,1]] (target:=M10615) (by rfl) n10615
def M10619 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,4,-2),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,6,-2)]
theorem n10619 : R M10619 G := by
  apply branch u v required M10619 false P81
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,-3,0,1,0,2],[-2,2,1,-2,0,1,0,1],[-1,1,0,0,0,0,0,0],[-5,5,0,-5,1,2,0,3],[-3,3,0,-3,0,2,0,2],[-6,6,0,-6,0,3,1,4],[-4,4,0,-4,0,2,0,3],[-6,6,0,-6,0,3,0,4]] (target:=M10618) (by rfl) n10618
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,2,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
def M10632 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,6,0,-4,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,8,0,-4,0),(0,0,0,0,10,0,-4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n10632 : R M10632 G := by
  apply branch u v required M10632 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,2,1,0,0,0,0,0],[1,1,0,1,0,0,0,0],[2,2,0,0,1,0,0,0],[2,2,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,1]] (target:=M10631) (by rfl) n10631
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,1,2,-2] (by decide +kernel) (by rfl)
def M10640 : List V := [(1,0,0,0,0,0,4,-4),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,6,-8)]
theorem n10640 : R M10640 G := by
  apply branch u v required M10640 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,0,0],[-2,0,-1,0,0,0,0,0],[-1,0,-1,1,0,0,0,0],[-1,0,-1,0,1,0,0,0],[-1,0,-1,0,0,1,0,0],[-3,0,-3,0,0,0,1,1],[-2,0,-2,0,0,0,0,1],[-3,0,-3,0,0,0,0,1]] (target:=M10638) (by rfl) n10638
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
def M10670 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,2)]
theorem n10670 : R M10670 G := by
  apply branch u v required M10670 false P29
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,2,0,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,2,-1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,-1,1],[-1,0,2,0,-1,-1,-1,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,0,-1,0,-1,1],[-2,0,2,0,-2,-1,-1,2],[-2,0,2,0,-2,-1,-2,2],[0,0,0,0,0,0,0,1]] (target:=M5910) (by rfl) n5910
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M10700 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,6,-4,-2)]
theorem n10700 : R M10700 G := by
  apply branch u v required M10700 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,2,0,0,-1,0],[-1,0,-1,1,0,1,0],[0,0,0,0,1,0,0],[2,0,2,0,0,-1,0],[2,0,2,0,0,-2,1],[1,0,1,0,0,-1,0]] (target:=M10697) (by rfl) n10697
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M10712 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n10712 : R M10712 G := by
  apply branch u v required M10712 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M10708) (by rfl) n10708
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[2,0,0,0,2,-2,1]] (target:=M10710) (by rfl) n10710
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,-1],[1,0,-1,0,1,0,0],[2,0,-2,0,2,0,-1]] (target:=M10708) (by rfl) n10708
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M10761 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,4,-4,4,-4)]
theorem n10761 : R M10761 G := by
  apply branch u v required M10761 false P17
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0],[-1,-1,1,0,0,0],[-2,-2,0,1,0,1],[-2,-2,0,0,1,1],[1,1,0,0,0,0],[2,2,0,0,0,-1]] (target:=M10743) (by rfl) n10743
  · exact castRows u v required _ [[1,1,1,0,0,-1],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M10747) (by rfl) n10747
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[-2,2,-2,1,0,0],[-2,2,-2,0,1,0],[2,-2,2,0,0,1],[1,-1,1,0,0,0]] (target:=M10758) (by rfl) n10758
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,-1] (by decide +kernel) (by rfl)
def M10800 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,0,0)]
theorem n10800 : R M10800 G := by
  apply branch u v required M10800 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[1,0,0,1,0,1],[1,0,0,1,0,0]] (target:=M867) (by rfl) n867
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M10798) (by rfl) n10798
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,0] (by decide +kernel) (by rfl)
def M10816 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-6)]
theorem n10816 : R M10816 G := by
  apply branch u v required M10816 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,1,0,1,-1,0,1,0],[-1,1,0,0,0,0,1,0],[-1,1,0,0,-1,1,1,0],[0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,1,1],[-1,1,0,0,-1,0,1,0]] (target:=M10815) (by rfl) n10815
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M10822 : List V := [(1,0,0,0,0,0,12,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,14,-2)]
theorem n10822 : R M10822 G := by
  apply branch u v required M10822 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,3,0,0],[-4,0,1,0,-4,4,0,1],[-2,0,0,1,-2,2,0,0],[-5,0,0,0,-4,5,0,1],[-4,0,0,0,-4,5,0,1],[-5,0,0,0,-5,5,1,1],[-3,0,0,0,-3,3,0,1],[-7,0,0,0,-7,7,0,2]] (target:=M10820) (by rfl) n10820
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,-3,0,0,3,-3],[-4,4,1,-4,0,0,4,-3],[-2,2,0,-1,0,0,2,-2],[-5,5,0,-5,1,0,5,-4],[-4,4,0,-4,0,1,4,-3],[-5,5,0,-5,0,0,6,-4],[-3,3,0,-3,0,0,3,-2],[-7,7,0,-7,0,0,7,-5]] (target:=M10820) (by rfl) n10820
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M10854 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,8,-8),(0,0,0,0,0,2,8,-8),(0,0,0,0,0,0,14,-12)]
theorem n10854 : R M10854 G := by
  apply branch u v required M10854 false P19
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,0,-4,5] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,2,0,-1],[3,-3,4,0,0,3,0,-1],[1,-1,1,1,0,1,0,-1],[5,-5,5,0,1,5,0,-2],[5,-5,5,0,0,6,0,-2],[5,-5,5,0,0,5,1,-2],[4,-4,4,0,0,4,0,-1],[7,-7,7,0,0,7,0,-2]] (target:=M1739) (by rfl) n1739
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,2,-1] (by decide +kernel) (by rfl)
def M10862 : List V := [(1,0,0,0,0,0,0,-8),(0,1,0,0,0,0,0,-4),(0,0,1,0,0,0,0,-12),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4)]
theorem n10862 : R M10862 G := by
  apply branch u v required M10862 false P100
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,2,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,1,0],[1,-1,1,0,1,0,1,0],[2,-2,0,1,2,0,2,0],[1,-1,0,0,2,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,-1,0,0,1,0,1,0]] (target:=M10861) (by rfl) n10861
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,1,-2,2,-2,0] (by decide +kernel) (by rfl)
def M10872 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n10872 : R M10872 G := by
  apply branch u v required M10872 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-1],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,0,1,0,1,-1,1,0,-1],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-1],[1,0,1,0,0,-1,1,1,-1],[-1,0,-1,0,0,1,-1,0,1]] (target:=M10871) (by rfl) n10871
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-1,0,21,0,-21,0,0,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,-1,0,0,-21,21,0,-21,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-8,7,0,0,0,7,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,20,0,-21,0,0,0,0,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,6,0,0,-7,0,0,-7,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,0,0,-4,6] (by decide +kernel) (by rfl)
def M10919 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,6,0,-6,0)]
theorem n10919 : R M10919 G := by
  apply branch u v required M10919 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,1],[0,0,1,0,0,0],[-1,0,0,1,-1,0],[-1,0,0,0,0,0],[-1,0,0,0,-1,1],[-3,0,0,0,-3,2]] (target:=M10897) (by rfl) n10897
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[0,0,1,0,0,0],[-2,2,0,1,-2,0],[-2,2,0,0,-1,0],[-2,2,0,0,-2,1],[-3,3,0,0,-3,1]] (target:=M10908) (by rfl) n10908
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,0,-1,1]] (target:=M10917) (by rfl) n10917
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M10918) (by rfl) n10918
def M10925 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,-2)]
theorem n10925 : R M10925 G := by
  apply branch u v required M10925 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,-1],[0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,1,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1,0],[-1,1,0,-1,0,0,1,-1]] (target:=M10924) (by rfl) n10924
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M10938 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n10938 : R M10938 G := by
  exact symmetry u v required M10938 M1807 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,3,0,-2],[0,0,0,1,0,4,0,-3],[0,0,1,0,0,1,0,-1],[0,1,0,0,0,2,0,-2],[0,0,0,0,1,2,0,-2],[0,0,0,0,0,2,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,5,0,-3]] (by rfl) n1807
def M10965 : List V := [(1,0,0,0,0,0,0,-4),(0,1,0,0,0,0,0,-12),(0,0,1,0,0,0,0,-8),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,-8),(0,0,0,0,0,0,2,0)]
theorem n10965 : R M10965 G := by
  apply branch u v required M10965 false P51
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-2,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,0,-1],[2,0,-1,0,2,2,0,-2],[1,0,-1,1,1,1,0,-1],[1,0,-1,0,2,1,0,-1],[0,0,0,0,0,1,0,0],[1,0,-1,0,1,1,1,-1],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,1,0,-1]] (target:=M10964) (by rfl) n10964
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M10972 : List V := [(1,0,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,6,-6)]
theorem n10972 : R M10972 G := by
  exact symmetry u v required M10972 M7258 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,-1],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n7258
def M10994 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n10994 : R M10994 G := by
  exact symmetry u v required M10994 M1093 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,4,0,-1],[0,0,0,1,0,2,0,-1],[0,0,1,0,0,3,0,-1],[0,1,0,0,0,1,0,-1],[0,0,0,0,1,1,0,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,5,0,-1]] (by rfl) n1093
def M11008 : List V := [(1,0,0,0,0,0,8,-8),(0,1,0,0,0,0,6,-8),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-8),(0,0,0,0,0,0,10,-12)]
theorem n11008 : R M11008 G := by
  apply branch u v required M11008 false P42
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,5,0,-4,0,0,-4,0],[-4,4,1,-4,0,0,-4,0],[-2,2,0,-1,0,0,-2,0],[-1,1,0,-1,1,0,-1,0],[-2,2,0,-2,0,1,-2,0],[-4,4,0,-4,0,0,-3,0],[-6,6,0,-6,0,0,-6,1],[-1,1,0,-1,0,0,-1,0]] (target:=M11007) (by rfl) n11007
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,0,-4,4] (by decide +kernel) (by rfl)
def M11025 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,-8,0),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,2)]
theorem n11025 : R M11025 G := by
  apply branch u v required M11025 false P60
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,1,-1,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,1]] (target:=M5400) (by rfl) n5400
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,4,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-4,0,4,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
def M11029 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,6,-2)]
theorem n11029 : R M11029 G := by
  apply branch u v required M11029 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0,0],[-1,0,2,0,-1,0,0,0],[-3,0,3,1,-3,0,0,1],[-2,0,2,0,-1,0,0,0],[-2,0,2,0,-2,1,0,0],[-1,0,1,0,-1,0,1,0],[-2,0,2,0,-2,0,0,1],[-3,0,3,0,-3,0,0,1]] (target:=M8750) (by rfl) n8750
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,0,0] (by decide +kernel) (by rfl)
def M11050 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,-2,0),(0,0,0,1,0,0,-4,0),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-8,0),(0,0,0,0,0,0,0,2)]
theorem n11050 : R M11050 G := by
  apply branch u v required M11050 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,1,0,1,-1,-1,0,0],[-1,1,0,0,0,-1,0,0],[-1,1,0,0,-1,0,0,0],[-1,1,0,0,-1,-1,1,0],[-1,1,0,0,-1,-1,0,0],[0,0,0,0,0,0,0,1]] (target:=M8198) (by rfl) n8198
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,1,0,-1] (by decide +kernel) (by rfl)
def M11051 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,6,-4)]
theorem n11051 : R M11051 G := by
  apply branch u v required M11051 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0,0],[-2,0,1,-2,0,0,0,1],[-1,0,0,0,0,0,0,0],[-2,0,0,-2,1,0,0,1],[-2,0,0,-2,0,1,0,1],[-1,0,0,-1,0,0,1,0],[-1,0,0,-1,0,0,0,1],[-3,0,0,-3,0,0,0,2]] (target:=M5497) (by rfl) n5497
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M11083 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,4,-6)]
theorem n11083 : R M11083 G := by
  apply branch u v required M11083 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,1,0,-1,0,0,-1],[-1,0,0,1,-1,0,0,-1],[-2,0,0,0,-1,0,0,-1],[-2,0,0,0,-2,1,0,-1],[-2,0,0,0,-2,0,1,-1],[-1,0,0,0,-1,0,0,0],[-2,0,0,0,-2,0,0,-1]] (target:=M11082) (by rfl) n11082
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,2,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M11101 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-8,4),(0,0,0,0,0,2,-4,2)]
theorem n11101 : R M11101 G := by
  apply branch u v required M11101 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,-1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,-2,0,-1,0],[-1,0,1,-1,0,-1,1],[-1,0,1,-1,0,-1,0]] (target:=M3780) (by rfl) n3780
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M11103 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-4,0,0),(0,0,0,0,0,0,4,-4)]
theorem n11103 : R M11103 G := by
  apply branch u v required M11103 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,-1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,0,2,-2,0,-1,0],[-1,0,1,-1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M3780) (by rfl) n3780
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
def M11121 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8),(0,0,0,0,0,0,6,-6)]
theorem n11121 : R M11121 G := by
  exact symmetry u v required M11121 M10333 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,2,-2],[0,0,1,0,0,2,-2],[0,1,0,0,0,0,0],[0,0,0,1,0,1,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,2,-1],[0,0,0,0,0,3,-2]] (by rfl) n10333
def M11133 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n11133 : R M11133 G := by
  exact symmetry u v required M11133 M2538 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-3,0,0,2],[-1,0,1,0,-1,0,0,1],[-1,1,0,0,-2,0,0,1],[-1,0,0,1,-4,0,0,2],[0,0,0,0,-3,0,0,1],[0,0,0,0,-3,0,1,1],[0,0,0,0,-5,1,0,1],[0,0,0,0,-5,0,0,2]] (by rfl) n2538
def M11142 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,4,0,2,-4),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n11142 : R M11142 G := by
  apply branch u v required M11142 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,-1,0],[-1,0,0,-1,1,-1,1],[1,0,0,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11141) (by rfl) n11141
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[1,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3780) (by rfl) n3780
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,0,0,-1,0],[-1,0,1,-1,1,-1,0],[1,0,-1,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3780) (by rfl) n3780
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,0,-1],[-1,0,1,0,0,0,0],[1,0,-1,0,1,0,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M11141) (by rfl) n11141
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M11151 : List V := [(1,0,0,0,0,0,-4,0),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,-6,0),(0,0,0,1,0,0,-8,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n11151 : R M11151 G := by
  apply branch u v required M11151 false P72
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,1,0,-1],[-1,0,2,0,-1,1,0,-1],[-1,0,1,1,-1,1,0,-1],[-1,0,1,0,0,1,0,-1],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,1,0,-1,1,0,-1],[0,0,0,0,0,0,0,1]] (target:=M11150) (by rfl) n11150
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,-2,2] (by decide +kernel) (by rfl)
def M11182 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n11182 : R M11182 G := by
  apply branch u v required M11182 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,36] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,9,0,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,0,27,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,-1],[1,-1,2,0,0,0,1,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,-1,1,0,0,0,2,0,-1],[1,-1,1,0,0,0,1,1,-1],[-1,1,-1,0,0,0,-1,0,1]] (target:=M4398) (by rfl) n4398
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,-27,0,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,-2,1] (by decide +kernel) (by rfl)
def M11213 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n11213 : R M11213 G := by
  exact symmetry u v required M11213 M1807 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,2],[-1,0,1,0,-4,4,0,2],[-1,0,0,1,-1,1,0,0],[-1,1,0,0,-2,2,0,1],[0,0,0,0,-3,2,0,2],[0,0,0,0,-3,2,1,2],[0,0,0,0,-1,0,0,1],[0,0,0,0,-5,5,0,3]] (by rfl) n1807
def M11226 : List V := [(1,0,0,0,0,0,8,-8),(0,1,0,0,0,0,6,-8),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-12)]
theorem n11226 : R M11226 G := by
  apply branch u v required M11226 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,1,0,0,-4,0,0,0],[-4,0,1,0,-4,0,0,0],[-2,0,0,1,-2,0,0,0],[-1,0,0,0,0,0,0,0],[-2,0,0,0,-2,1,0,0],[-4,0,0,0,-4,0,1,0],[-6,0,0,0,-6,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M10924) (by rfl) n10924
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,-2,0,1] (by decide +kernel) (by rfl)
def M11232 : List V := [(1,0,0,0,0,0,8,-6),(0,1,0,0,0,0,10,-8),(0,0,1,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,6,-6),(0,0,0,0,0,0,12,-10)]
theorem n11232 : R M11232 G := by
  apply branch u v required M11232 false P8
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,2,0,-1],[1,0,0,1,0,1,0,-1],[3,0,-3,4,0,3,0,-1],[4,0,-4,4,1,4,0,-1],[4,0,-4,4,0,5,0,-1],[3,0,-3,3,0,3,1,-1],[1,0,-1,1,0,1,0,0],[6,0,-6,6,0,6,0,-1]] (target:=M6377) (by rfl) n6377
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M11257 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,10,-4)]
theorem n11257 : R M11257 G := by
  apply branch u v required M11257 false P68
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,2,0,-1,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,2,0,0],[2,-2,3,0,0,2,0,0],[2,-2,2,1,0,2,0,0],[1,-1,1,0,1,1,0,0],[0,0,0,0,0,1,0,0],[2,-2,2,0,0,2,1,0],[2,-2,2,0,0,2,0,1],[1,-1,1,0,0,1,0,0]] (target:=M10924) (by rfl) n10924
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-2,-1,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,0,0] (by decide +kernel) (by rfl)
def M11286 : List V := [(1,0,0,0,0,0,0,12),(0,1,0,0,0,0,0,16),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,16),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,20)]
theorem n11286 : R M11286 G := by
  apply branch u v required M11286 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-7,0,0,0,0,-6,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,-18,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,0,0,-6,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,0,-6,0,0,6,0,-6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,1,-1,-1],[-1,1,1,0,-1,0,1,-1,-1],[0,0,0,1,0,0,0,0,0],[-1,1,0,0,0,0,1,-1,-1],[0,0,0,0,0,1,0,0,0],[-1,1,0,0,-1,0,2,-1,-1],[0,0,0,0,0,0,0,1,0],[1,-1,0,0,1,0,-1,1,1]] (target:=M11285) (by rfl) n11285
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-6,6,0,-6,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,-18,0,18,-18,0,18,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-6,6,0,0,6,-3] (by decide +kernel) (by rfl)
#print axioms n10449
end Sun34.PaperC.Five
