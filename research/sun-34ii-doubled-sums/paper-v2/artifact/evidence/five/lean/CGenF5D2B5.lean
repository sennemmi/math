import CGenF5Level1
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5358 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,2),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n5358 : R M5358 G := by
  apply branch u v required M5358 false P24
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[2,0,1,0,2,-1,0,-1],[3,0,0,1,3,-2,0,-1],[2,0,0,0,3,-1,0,-1],[3,0,0,0,3,-1,0,-1],[4,0,0,0,4,-2,1,-1],[2,0,0,0,2,-1,0,0],[4,0,0,0,4,-2,0,-1]] (target:=M5355) (by rfl) n5355
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,8,-1,0,-7,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,1,0,-1] (by decide +kernel) (by rfl)
def M5414 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,6,2,-8),(0,0,0,0,0,0,4,-4)]
theorem n5414 : R M5414 G := by
  apply branch u v required M5414 false P25
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,-1,1],[0,0,1,0,0,0,0,0],[2,2,0,1,0,-2,-1,1],[0,0,0,0,1,0,0,0],[2,2,0,0,0,-1,-1,1],[1,1,0,0,0,-1,0,1],[3,3,0,0,0,-3,-1,3],[3,3,0,0,0,-3,-1,2]] (target:=M5409) (by rfl) n5409
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,0,2,-2,0,2],[3,0,1,0,3,-3,1,2],[4,0,0,1,4,-4,1,3],[0,0,0,0,1,0,0,0],[4,0,0,0,4,-3,1,3],[5,0,0,0,5,-5,2,4],[3,0,0,0,3,-3,1,3],[6,0,0,0,6,-6,2,5]] (target:=M5413) (by rfl) n5413
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,-2,0],[-3,3,1,0,-3,0,-2,-1],[-4,4,0,1,-4,0,-3,-1],[0,0,0,0,1,0,0,0],[-4,4,0,0,-4,1,-3,-1],[-5,5,0,0,-5,0,-3,-1],[-3,3,0,0,-3,0,-2,0],[-6,6,0,0,-6,0,-4,-1]] (target:=M5413) (by rfl) n5413
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [7,1,-8,0,7,0,-3,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-13,1,-1,13,-13,0,-5,-10] (by decide +kernel) (by rfl)
def M5437 : List V := [(1,0,0,0,0,0,-4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,10,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,10,-4)]
theorem n5437 : R M5437 G := by
  apply branch u v required M5437 false P59
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,1],[0,0,1,0,0,0,0],[1,0,1,1,0,0,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,1,0,0,0,0],[-1,0,-1,0,0,0,1]] (target:=M5433) (by rfl) n5433
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M5554 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n5554 : R M5554 G := by
  apply branch u v required M5554 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[1,0,1,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[3,0,0,0,3,-3,2],[2,0,0,0,2,-2,1]] (target:=M5552) (by rfl) n5552
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M5585 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n5585 : R M5585 G := by
  apply branch u v required M5585 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,-1],[-1,0,2,-1,0,-1,1],[-2,0,2,-1,0,-1,2],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,1],[-3,0,3,-3,0,-1,3],[0,0,0,0,0,0,1]] (target:=M5584) (by rfl) n5584
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M5703 : List V := [(1,0,0,0,0,2,0,4),(0,1,0,0,0,2,0,8),(0,0,1,0,0,2,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,0,8),(0,0,0,0,0,4,0,12),(0,0,0,0,0,0,2,0)]
theorem n5703 : R M5703 G := by
  apply branch u v required M5703 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,0,0],[-1,1,1,-1,0,0,0,0],[-1,1,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,1,0,-1,0,1,0,0],[1,-1,0,1,0,0,0,0],[0,0,0,0,0,0,0,1],[-2,2,0,-2,0,0,1,0]] (target:=M5700) (by rfl) n5700
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,1,1,-1,-1,0,0],[-1,0,0,2,-1,-1,0,0],[0,0,0,0,1,0,0,0],[-1,0,0,1,-1,0,0,0],[-2,0,0,2,-2,-2,1,0],[0,0,0,0,0,0,0,1],[1,0,0,-1,1,1,0,0]] (target:=M5702) (by rfl) n5702
def M5729 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,4,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,6)]
theorem n5729 : R M5729 G := by
  apply branch u v required M5729 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,1,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0,0],[2,-2,1,0,2,0,0,0],[2,-2,0,1,2,0,0,-1],[0,0,0,0,1,0,0,0],[2,-2,0,0,2,1,0,-1],[3,-3,0,0,3,1,0,-1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M5728) (by rfl) n5728
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,-1,0,1] (by decide +kernel) (by rfl)
def M5740 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n5740 : R M5740 G := by
  apply branch u v required M5740 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[1,0,1,0,1,-1,0],[2,0,0,1,2,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[3,0,0,0,3,-1,0],[0,0,0,0,0,0,1]] (target:=M5735) (by rfl) n5735
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,-2,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0],[2,0,1,-2,2,0,0],[1,0,0,0,1,0,0],[0,0,0,0,1,0,0],[2,0,0,-2,2,1,0],[3,0,0,-3,3,1,0],[0,0,0,0,0,0,1]] (target:=M5739) (by rfl) n5739
def M5766 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,6,-6)]
theorem n5766 : R M5766 G := by
  apply branch u v required M5766 false P25
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0,-1],[2,2,1,0,0,-2,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[2,2,0,0,0,-1,0,-1],[3,3,0,0,0,-3,1,-1],[1,1,0,0,0,-1,0,0],[3,3,0,0,0,-3,0,-1]] (target:=M5761) (by rfl) n5761
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,-2,0,0],[1,0,1,1,0,-1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[4,0,0,4,0,-3,0,1],[3,0,0,3,0,-3,1,1],[2,0,0,2,0,-2,0,1],[3,0,0,3,0,-3,0,1]] (target:=M5764) (by rfl) n5764
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,0,-2],[-1,1,1,-1,0,0,0,-1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-4,4,0,-4,0,1,0,-3],[-3,3,0,-3,0,0,1,-2],[-2,2,0,-2,0,0,0,-1],[-3,3,0,-3,0,0,0,-2]] (target:=M5764) (by rfl) n5764
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-1,-1] (by decide +kernel) (by rfl)
def M5781 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-6,0),(0,0,0,0,0,0,0,4)]
theorem n5781 : R M5781 G := by
  apply branch u v required M5781 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,-1,0],[0,0,0,1,0,0,0],[1,-1,0,1,1,-1,0],[2,-2,0,2,0,-1,-1],[1,-1,0,1,0,-1,0],[0,0,0,0,0,0,1]] (target:=M5778) (by rfl) n5778
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M5780) (by rfl) n5780
def M5924 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-6,0)]
theorem n5924 : R M5924 G := by
  apply branch u v required M5924 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-2,0,2,0,-2,0,1],[-3,0,3,0,-3,0,1]] (target:=M5923) (by rfl) n5923
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M6033 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,2,-6),(0,0,0,0,0,4,4,-8)]
theorem n6033 : R M6033 G := by
  apply branch u v required M6033 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[-1,0,1,0,-1,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[-1,0,0,0,-1,1,0],[2,0,0,0,2,-2,1]] (target:=M6031) (by rfl) n6031
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6044 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,-2),(0,0,1,0,2,0,0,-2),(0,0,0,1,2,0,0,-4),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n6044 : R M6044 G := by
  apply branch u v required M6044 false P36
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,1,-1,0,0,-1,1],[-1,1,0,0,0,0,-1,1],[-1,1,0,-1,1,0,-1,1],[-1,1,0,-1,0,1,-1,1],[-1,1,0,-1,0,0,0,1],[-1,1,0,-1,0,0,-1,2],[-1,1,0,-1,0,0,-1,1]] (target:=M6043) (by rfl) n6043
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M6058 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,2,0,-8),(0,0,1,0,0,2,0,-6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-8),(0,0,0,0,0,4,0,-12),(0,0,0,0,0,0,2,-2)]
theorem n6058 : R M6058 G := by
  apply branch u v required M6058 false P41
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1,1],[-1,1,1,-1,0,0,-1,1],[-1,1,0,0,0,0,-1,1],[-2,2,0,-2,1,0,-1,2],[-1,1,0,-1,0,1,-1,1],[-1,1,0,-1,0,0,0,1],[-2,2,0,-2,0,0,-1,3],[-2,2,0,-2,0,0,-1,2]] (target:=M6057) (by rfl) n6057
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M6088 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,4,-8),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,6,-6)]
theorem n6088 : R M6088 G := by
  apply branch u v required M6088 false P34
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0,0],[2,0,1,2,0,-2,0,1],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[1,0,0,1,0,0,0,0],[2,0,0,2,0,-2,1,1],[1,0,0,1,0,-1,0,1],[3,0,0,3,0,-3,0,2]] (target:=M6084) (by rfl) n6084
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M6095 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,4,-4),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,6,-6)]
theorem n6095 : R M6095 G := by
  apply branch u v required M6095 false P34
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,-2,0,-1],[4,0,1,4,0,-2,0,-2],[2,0,0,3,0,-1,0,-1],[1,0,0,1,1,-1,0,-1],[3,0,0,3,0,-1,0,-1],[4,0,0,4,0,-2,1,-2],[4,0,0,4,0,-2,0,-1],[6,0,0,6,0,-3,0,-2]] (target:=M6092) (by rfl) n6092
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,2,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,3,0,0,-3,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M6105 : List V := [(1,0,0,0,0,4,2,0),(0,1,0,0,0,6,4,0),(0,0,1,0,0,6,2,2),(0,0,0,1,0,2,2,2),(0,0,0,0,2,4,2,0),(0,0,0,0,0,8,4,0),(0,0,0,0,0,0,0,4)]
theorem n6105 : R M6105 G := by
  apply branch u v required M6105 false P68
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0,1],[1,0,1,0,1,0,-1,0],[-1,0,0,1,-1,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,0,1],[1,0,0,0,1,0,0,0],[-2,0,0,0,-2,0,1,1],[0,0,0,0,0,0,0,1]] (target:=M6103) (by rfl) n6103
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,1,-1,1],[1,0,0,1,0,-1,0,0],[-1,0,1,0,0,1,-1,0],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,2,-1,1],[1,0,-1,1,0,-1,1,0],[-2,0,2,-2,0,2,-1,1],[0,0,0,0,0,0,0,1]] (target:=M6103) (by rfl) n6103
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M6118 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4)]
theorem n6118 : R M6118 G := by
  apply branch u v required M6118 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,-1,0,1,0,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1],[2,0,2,0,0,-1,0]] (target:=M6114) (by rfl) n6114
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M6126 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n6126 : R M6126 G := by
  apply branch u v required M6126 true P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,24,0,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,-24,0,0,-6,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,-24,0,0,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,3,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-2,0,0,2,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M6125) (by rfl) n6125
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,-12,0,3,-3,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,0,24,-6,0,6,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,12,-12,0,3,-3,3] (by decide +kernel) (by rfl)
def M6139 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,6,-2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,-4,-2),(0,0,0,0,0,8,-4,-4)]
theorem n6139 : R M6139 G := by
  apply branch u v required M6139 false P14
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,-2,0,-2,1],[-1,0,2,-1,0,-1,0],[-1,0,1,0,0,-1,0],[-3,0,3,-3,1,-3,2],[-2,0,2,-2,0,-1,1],[-1,0,1,-1,0,-1,1],[-4,0,4,-4,0,-4,3]] (target:=M6138) (by rfl) n6138
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,-1] (by decide +kernel) (by rfl)
def M6180 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,2,-2),(0,0,0,0,6,0,2,-8),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n6180 : R M6180 G := by
  apply branch u v required M6180 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[5,0,1,0,5,-4,0,-1],[0,0,0,1,0,0,0,0],[4,0,0,0,5,-3,0,-1],[5,0,0,0,5,-3,0,-1],[3,0,0,0,3,-2,1,-1],[3,0,0,0,3,-2,0,0],[6,0,0,0,6,-4,0,-1]] (target:=M6178) (by rfl) n6178
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,-1,-4,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,-4,0,-1,4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M6188 : List V := [(1,0,0,0,0,0,10,-8),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,12,-12)]
theorem n6188 : R M6188 G := by
  apply branch u v required M6188 false P29
  apply ten
  · exact castRows u v required _ [[2,3,0,0,0,-2,0,-2],[0,0,1,0,0,0,0,0],[2,2,0,1,0,-2,0,-2],[1,1,0,0,1,-1,0,-1],[3,3,0,0,0,-2,0,-2],[1,1,0,0,0,-1,1,-1],[2,2,0,0,0,-2,0,-1],[3,3,0,0,0,-3,0,-2]] (target:=M6184) (by rfl) n6184
  · exact castRows u v required _ [[4,1,4,0,0,-4,0,0],[0,0,1,0,0,0,0,0],[3,0,3,1,0,-3,0,0],[1,0,1,0,1,-1,0,0],[2,0,2,0,0,-1,0,0],[4,0,4,0,0,-4,1,0],[6,0,6,0,0,-6,0,1],[1,0,1,0,0,-1,0,0]] (target:=M6186) (by rfl) n6186
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,5,0,0,-4,0,-4,0],[0,0,1,0,0,0,0,0],[-3,3,0,1,-3,0,-3,0],[-1,1,0,0,0,0,-1,0],[-2,2,0,0,-2,1,-2,0],[-4,4,0,0,-4,0,-3,0],[-6,6,0,0,-6,0,-6,1],[-1,1,0,0,-1,0,-1,0]] (target:=M6186) (by rfl) n6186
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-2,0] (by decide +kernel) (by rfl)
def M6197 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,6,2,0,-8),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n6197 : R M6197 G := by
  apply branch u v required M6197 false P24
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,1,0],[2,2,1,0,0,-2,1,0],[0,0,0,1,0,0,0,0],[1,1,0,0,1,-1,0,0],[2,2,0,0,0,-1,1,0],[3,3,0,0,0,-2,2,0],[3,3,0,0,0,-2,1,1],[3,3,0,0,0,-2,1,0]] (target:=M6194) (by rfl) n6194
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,3,-3,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,1,0,2] (by decide +kernel) (by rfl)
def M6218 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,2)]
theorem n6218 : R M6218 G := by
  apply branch u v required M6218 false P85
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,0,0],[1,1,0,0,0,0,1]] (target:=M6211) (by rfl) n6211
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,0,0,-1,-1,1],[1,0,0,0,1,1,0]] (target:=M6214) (by rfl) n6214
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M6273 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,10),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-14)]
theorem n6273 : R M6273 G := by
  apply branch u v required M6273 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,1,0,0,0,0,0,0],[1,1,0,0,0,-1,1,0],[2,2,0,0,0,-2,0,1],[1,1,0,0,0,-1,0,0]] (target:=M6270) (by rfl) n6270
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-3,0] (by decide +kernel) (by rfl)
def M6292 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-14),(0,0,0,0,0,0,2,-2)]
theorem n6292 : R M6292 G := by
  apply branch u v required M6292 false P88
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,1,1,-1,-1,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0,0],[-2,0,0,2,-2,-2,1,0],[-1,0,0,1,-1,-1,0,1],[-1,0,0,1,-1,-1,0,0]] (target:=M6291) (by rfl) n6291
def M6393 : List V := [(1,0,0,0,0,8,2,0),(0,1,0,0,0,2,2,0),(0,0,1,0,0,10,2,0),(0,0,0,1,0,6,2,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,12,2,0),(0,0,0,0,0,0,0,2)]
theorem n6393 : R M6393 G := by
  apply branch u v required M6393 false P27
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,0,1,-1,1,0,0],[-1,0,0,0,0,1,0,0],[0,0,0,0,0,1,0,0],[-1,0,0,0,-1,1,1,0],[1,0,0,0,1,-1,0,0],[0,0,0,0,0,0,0,1]] (target:=M6391) (by rfl) n6391
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
def M6474 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,2,-2,-4),(0,0,0,0,0,4,0,-4)]
theorem n6474 : R M6474 G := by
  apply branch u v required M6474 false P21
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,1],[0,0,1,0,0,0,0],[-2,2,0,-1,0,-1,1],[0,0,0,0,1,0,0],[-3,3,0,-3,0,-1,2],[-2,2,0,-2,0,-1,2],[-4,4,0,-4,0,-2,3]] (target:=M6472) (by rfl) n6472
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,1],[0,0,0,0,0,0,1],[-1,0,1,-1,0,0,1]] (target:=M6473) (by rfl) n6473
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,1],[0,0,1,0,0,0,0],[-2,0,2,1,-2,-1,1],[0,0,0,0,1,0,0],[-3,0,3,0,-3,-1,2],[-2,0,2,0,-2,-1,2],[-4,0,4,0,-4,-2,3]] (target:=M6472) (by rfl) n6472
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,0] (by decide +kernel) (by rfl)
def M6521 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,2,-4)]
theorem n6521 : R M6521 G := by
  apply branch u v required M6521 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[-1,0,-1,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1],[2,0,2,0,0,-1,0]] (target:=M6517) (by rfl) n6517
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,0] (by decide +kernel) (by rfl)
def M6558 : List V := [(1,0,0,0,0,0,-2,0),(0,1,0,0,0,0,-6,0),(0,0,1,0,0,0,-10,0),(0,0,0,1,0,0,-8,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n6558 : R M6558 G := by
  apply branch u v required M6558 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0],[-1,0,1,-1,0,1,0],[-1,0,0,0,0,1,0],[-1,0,0,-1,1,1,0],[0,0,0,0,0,1,0],[-1,0,0,-1,0,1,1],[-1,0,0,-1,0,1,0]] (target:=M6556) (by rfl) n6556
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6586 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,14,-8),(0,0,1,0,0,0,10,-4),(0,0,0,1,0,0,12,-6),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,14,-8),(0,0,0,0,0,0,16,-8)]
theorem n6586 : R M6586 G := by
  apply branch u v required M6586 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,1,-3,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,0,0],[4,0,-3,0,4,0,0,0],[2,0,-2,1,2,0,0,0],[3,0,-3,0,4,0,0,0],[2,0,-2,0,2,1,0,0],[4,0,-4,0,4,0,1,0],[4,0,-4,0,4,0,0,1],[1,0,-1,0,1,0,0,0]] (target:=M6585) (by rfl) n6585
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M6599 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0)]
theorem n6599 : R M6599 G := by
  apply branch u v required M6599 false P10
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,0,0,1]] (target:=M6598) (by rfl) n6598
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M6626 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0)]
theorem n6626 : R M6626 G := by
  apply branch u v required M6626 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6610) (by rfl) n6610
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6617) (by rfl) n6617
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6625) (by rfl) n6625
def M6673 : List V := [(1,0,0,0,0,6,0,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,8,-2,-4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,10,-2,-8)]
theorem n6673 : R M6673 G := by
  apply branch u v required M6673 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[0,0,1,0,0,0,0],[-3,0,3,1,-3,-3,1],[0,0,0,0,1,0,0],[-4,0,4,0,-4,-3,2],[-3,0,3,0,-3,-3,2],[-5,0,5,0,-5,-5,3]] (target:=M6672) (by rfl) n6672
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,-1] (by decide +kernel) (by rfl)
def M6702 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,2,-4,4),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,6,2,-8)]
theorem n6702 : R M6702 G := by
  apply branch u v required M6702 false P22
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,-3,0,0,0,2],[-1,0,0,0,0,0,0],[-2,0,-2,1,0,0,1],[-1,0,-1,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,-1,0,0,0,1],[-3,0,-3,0,0,0,2]] (target:=M6700) (by rfl) n6700
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,0,1],[-2,0,1,0,-2,0,0],[-1,0,0,1,-1,0,0],[-2,0,0,0,-1,0,0],[0,0,0,0,0,1,0],[-2,0,0,0,-2,0,1],[-3,0,0,0,-3,0,1]] (target:=M6701) (by rfl) n6701
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M6721 : List V := [(1,0,0,0,0,6,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,8,-4,0)]
theorem n6721 : R M6721 G := by
  apply branch u v required M6721 false P17
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,3,0,-3,-3,0],[-1,0,2,0,-1,-1,0],[-2,0,2,1,-2,-2,0],[-1,0,1,0,0,-1,0],[-1,0,1,0,-1,0,0],[-3,0,3,0,-3,-3,1],[-4,0,4,0,-4,-4,1]] (target:=M6719) (by rfl) n6719
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
def M6732 : List V := [(1,0,0,0,0,6,0,0),(0,1,0,0,0,10,0,0),(0,0,1,0,0,12,0,0),(0,0,0,1,0,10,0,2),(0,0,0,0,2,8,0,0),(0,0,0,0,0,14,0,0),(0,0,0,0,0,0,2,0)]
theorem n6732 : R M6732 G := by
  apply branch u v required M6732 false P55
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,3,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,-9,3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,5,0,-4,0,4,-1,0],[-2,2,1,-2,0,2,-1,0],[-1,1,0,0,0,1,-1,0],[-2,2,0,-2,1,2,-1,0],[-3,3,0,-3,0,4,-1,0],[-1,1,0,-1,0,1,0,0],[0,0,0,0,0,0,0,1],[-7,7,0,-7,0,7,-1,0]] (target:=M6729) (by rfl) n6729
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,-3,3,0,0,3],[5,0,1,-5,5,0,0,5],[6,0,0,-5,6,0,0,6],[5,0,0,-5,6,0,0,5],[4,0,0,-4,4,1,0,4],[6,0,0,-6,6,0,1,6],[0,0,0,0,0,0,0,1],[7,0,0,-7,7,0,1,7]] (target:=M6731) (by rfl) n6731
def M6781 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-8)]
theorem n6781 : R M6781 G := by
  apply branch u v required M6781 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,-1,0,0],[0,0,0,1,0,0,0,0],[1,1,0,0,1,-1,0,0],[1,1,0,0,0,0,0,0],[2,2,0,0,0,-2,1,1],[1,1,0,0,0,-1,0,1],[2,2,0,0,0,-2,0,1]] (target:=M6778) (by rfl) n6778
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,1] (by decide +kernel) (by rfl)
def M6816 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-6,2),(0,0,0,0,0,4,-8,4)]
theorem n6816 : R M6816 G := by
  apply branch u v required M6816 false P29
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,2,0,0,0,-1,0],[2,2,0,0,0,-2,1],[1,1,0,0,0,-1,0]] (target:=M6810) (by rfl) n6810
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[1,0,1,1,0,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[2,0,0,2,0,-1,0],[2,0,0,2,0,-2,1],[1,0,0,1,0,-1,0]] (target:=M6812) (by rfl) n6812
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[-2,0,1,0,-2,2,-2],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,0,-1,2,-1],[-2,0,0,0,-2,2,-1],[1,0,0,0,1,-1,1]] (target:=M6814) (by rfl) n6814
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[2,-2,1,2,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,0],[2,-2,0,2,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M6814) (by rfl) n6814
  · exact castRows u v required _ [[-1,2,0,0,-1,0,-1],[-1,1,1,0,-1,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-2,2,0,0,-2,1,-2],[-2,2,0,0,-2,0,-1],[-1,1,0,0,-1,0,-1]] (target:=M6812) (by rfl) n6812
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M6837 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,-2,2)]
theorem n6837 : R M6837 G := by
  apply branch u v required M6837 false P72
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,1,0,0,1],[1,0,0,1,0,0,0]] (target:=M6828) (by rfl) n6828
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[2,0,1,0,2,-1,-1],[0,0,0,1,0,0,0],[1,0,0,0,2,-1,-1],[1,0,0,0,1,0,0],[2,0,0,0,2,-1,0],[2,0,0,0,2,-1,-1]] (target:=M6833) (by rfl) n6833
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M6871 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,2,-4),(0,0,1,0,0,0,-2,4),(0,0,0,1,4,0,4,-6),(0,0,0,0,6,0,6,-12),(0,0,0,0,0,2,2,-4)]
theorem n6871 : R M6871 G := by
  apply branch u v required M6871 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,1,0],[-1,0,0,0,0,0,0],[-3,0,-3,1,0,2,0],[-1,0,-1,0,1,0,0],[-1,0,-1,0,0,1,0],[0,0,0,0,0,0,1],[-3,0,-3,0,0,2,0]] (target:=M6867) (by rfl) n6867
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,1],[-2,2,-1,0,0,0,2],[-3,3,-3,1,0,1,3],[-2,2,-2,0,1,0,2],[-2,2,-2,0,0,1,2],[0,0,0,0,0,0,1],[-3,3,-3,0,0,1,3]] (target:=M6868) (by rfl) n6868
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0],[2,0,-1,0,2,0,0],[3,0,-3,1,3,1,0],[2,0,-2,0,3,0,0],[2,0,-2,0,2,1,0],[0,0,0,0,0,0,1],[3,0,-3,0,3,1,0]] (target:=M6870) (by rfl) n6870
  · exact castRows u v required _ [[2,1,0,-2,2,-1,0],[1,0,1,-1,1,-1,0],[3,0,0,-2,3,-1,0],[1,0,0,-1,2,-1,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,0,1],[3,0,0,-3,3,-1,0]] (target:=M6867) (by rfl) n6867
def M6888 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,0,2,-2)]
theorem n6888 : R M6888 G := by
  apply branch u v required M6888 false P72
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,1],[-2,0,-1,0,0,-1,2],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[-1,0,-1,0,0,0,1],[-2,0,-2,0,0,-1,2],[0,0,0,0,0,0,1]] (target:=M6882) (by rfl) n6882
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,-1,1,0,1],[0,0,0,0,0,1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,0,-1]] (target:=M6885) (by rfl) n6885
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6896 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,4,0,0,0),(0,0,0,0,6,2,0,-2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,-2)]
theorem n6896 : R M6896 G := by
  apply branch u v required M6896 false P61
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,0,-1,0,1,1,0],[0,0,0,0,0,0,1,0],[-1,0,0,-1,0,0,1,1],[-1,0,0,-1,0,0,1,0]] (target:=M6890) (by rfl) n6890
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,-1,0,-2],[1,-1,2,0,0,-1,0,-1],[0,0,0,1,0,0,0,0],[1,-1,1,0,1,-1,0,-1],[1,-1,1,0,0,0,0,-1],[0,0,0,0,0,0,1,0],[3,-3,3,0,0,-1,-1,-2],[3,-3,3,0,0,-1,-1,-3]] (target:=M6893) (by rfl) n6893
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,2,0,-2,-1,0,1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,-1,0,0,1,1,0,-1],[0,0,0,0,0,0,1,0],[1,-1,0,0,1,0,0,0],[1,-1,0,0,1,0,0,-1]] (target:=M6890) (by rfl) n6890
  · exact castRows u v required _ [[-1,1,1,-1,0,-1,1,0],[-2,0,3,-2,0,-2,1,0],[0,0,0,1,0,0,0,0],[-2,0,2,-2,1,-2,1,0],[-2,0,2,-2,0,-1,1,0],[0,0,0,0,0,0,1,0],[-3,0,3,-3,0,-2,1,1],[-3,0,3,-3,0,-2,1,0]] (target:=M6895) (by rfl) n6895
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,2,0,-3,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,-1,2,0],[1,0,1,-1,1,-1,1,0],[0,0,0,1,0,0,0,0],[1,0,0,-1,2,-1,1,0],[1,0,0,-1,1,0,1,0],[0,0,0,0,0,0,1,0],[3,0,0,-3,3,-1,2,1],[3,0,0,-3,3,-1,2,0]] (target:=M6893) (by rfl) n6893
def M6967 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,2,4,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,4,2,0),(0,0,0,0,0,0,6,0)]
theorem n6967 : R M6967 G := by
  apply branch u v required M6967 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,1,-1],[-3,3,1,-3,0,0,1,-1],[-5,5,0,-4,0,0,2,-1],[-3,3,0,-3,1,0,1,-1],[-4,4,0,-4,0,1,2,-1],[-5,5,0,-5,0,0,3,-1],[-2,2,0,-2,0,0,1,0],[-6,6,0,-6,0,0,3,-1]] (target:=M6963) (by rfl) n6963
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,2,-1,-1],[3,0,-2,0,3,3,-2,-1],[5,0,-5,1,5,5,-3,-1],[3,0,-3,0,4,3,-2,-1],[4,0,-4,0,4,5,-2,-1],[5,0,-5,0,5,5,-2,-1],[2,0,-2,0,2,2,-1,0],[6,0,-6,0,6,6,-3,-1]] (target:=M6963) (by rfl) n6963
  · exact castRows u v required _ [[2,1,0,-2,2,2,0,-2],[2,0,1,-2,2,2,0,-2],[1,0,0,0,1,1,0,-1],[2,0,0,-2,3,2,0,-2],[1,0,0,-1,1,2,0,-1],[1,0,0,-1,1,1,1,-1],[2,0,0,-2,2,2,0,-1],[3,0,0,-3,3,3,0,-2]] (target:=M6966) (by rfl) n6966
def M6974 : List V := [(1,0,0,0,0,12,-4,0),(0,1,0,0,0,6,-2,0),(0,0,1,0,0,14,-6,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-2,0),(0,0,0,0,0,16,-6,0)]
theorem n6974 : R M6974 G := by
  apply branch u v required M6974 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1],[-3,3,-2,0,0,0,-1],[-1,1,-1,1,0,0,-1],[-4,4,-4,0,1,0,-1],[-3,3,-3,0,0,1,-1],[-1,1,-1,0,0,0,0],[-4,4,-4,0,0,0,-1]] (target:=M6973) (by rfl) n6973
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M6984 : List V := [(1,0,0,0,0,10,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,12,0,0),(0,0,0,1,0,2,0,2),(0,0,0,0,2,4,0,0),(0,0,0,0,0,14,0,0),(0,0,0,0,0,0,2,0)]
theorem n6984 : R M6984 G := by
  apply branch u v required M6984 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [10,9,0,0,0,0,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-15,-1,-15,0,0,0,5,-15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [15,-16,15,0,0,0,5,15] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-6,7,0,-6,0,0,1,0],[-1,1,1,-1,0,0,0,0],[-3,3,0,-2,0,0,0,0],[-4,4,0,-4,1,0,1,0],[-1,1,0,-1,0,1,0,0],[-3,3,0,-3,0,0,1,0],[0,0,0,0,0,0,0,1],[-7,7,0,-7,0,0,2,0]] (target:=M6980) (by rfl) n6980
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,-4,4,4,1,0],[3,0,1,-3,3,3,1,0],[2,0,0,-1,2,2,0,0],[5,0,0,-5,6,5,2,0],[3,0,0,-3,3,4,1,0],[2,0,0,-2,2,2,1,0],[0,0,0,0,0,0,0,1],[7,0,0,-7,7,7,3,0]] (target:=M6983) (by rfl) n6983
def M6995 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n6995 : R M6995 G := by
  apply branch u v required M6995 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,2,0,-1,0,-1],[-1,0,1,1,-1,0,-1],[-1,0,1,0,0,0,-1],[-2,0,2,0,-2,1,-1],[-1,0,1,0,-1,0,0],[-2,0,2,0,-2,0,-1]] (target:=M6994) (by rfl) n6994
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M7060 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,4,0,2),(0,0,0,0,0,6,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n7060 : R M7060 G := by
  apply branch u v required M7060 false P27
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,-5,0,0,2,-5,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,1,0,0,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1]] (target:=M7057) (by rfl) n7057
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
#print axioms n5358
end Sun34.PaperC.Five
