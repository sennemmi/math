import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M5868 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n5868 : R M5868 G := by
  apply branch u v required M5868 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,1,0],[1,0,0,1,0,-1,0,0,0]] (target:=M5867) (by rfl) n5867
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,0,27,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,1,0,0,0,1,1,0],[-1,1,-1,0,0,0,-1,0,0]] (target:=M5867) (by rfl) n5867
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,27,0,0,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,0,8,0,-8,8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,0,0,-4,0] (by decide +kernel) (by rfl)
def M5879 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-10),(0,0,0,0,0,0,2,-14)]
theorem n5879 : R M5879 G := by
  apply branch u v required M5879 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,0,-1,1,1,0,0,-1],[1,0,-1,0,2,0,0,-1],[1,0,-1,0,1,1,0,-1],[1,0,-1,0,1,0,1,-1],[2,0,-2,0,2,0,0,-1],[1,0,-1,0,1,0,0,-1]] (target:=M3901) (by rfl) n3901
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M5891 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-10),(0,0,0,0,0,0,2,-18)]
theorem n5891 : R M5891 G := by
  apply branch u v required M5891 false P63
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[1,-1,0,1,1,0,0,-1],[1,-1,0,0,2,0,0,-1],[1,-1,0,0,1,1,0,-1],[1,-1,0,0,1,0,1,-1],[2,-2,0,0,2,0,0,-1],[1,-1,0,0,1,0,0,-1]] (target:=M5890) (by rfl) n5890
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M5911 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,10,-6)]
theorem n5911 : R M5911 G := by
  apply branch u v required M5911 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,2,0,0],[-3,0,1,-3,0,3,0,0],[-1,0,0,0,0,1,0,0],[0,0,0,0,1,0,0,0],[-1,0,0,-1,0,2,0,0],[-2,0,0,-2,0,2,1,0],[-3,0,0,-3,0,3,0,1],[-1,0,0,-1,0,1,0,0]] (target:=M5910) (by rfl) n5910
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M5932 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n5932 : R M5932 G := by
  apply branch u v required M5932 false P27
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,1,1,0,-1,0,1,0],[1,0,1,0,1,-1,0,1,0],[1,0,1,0,0,0,0,1,0],[1,0,1,0,0,-1,1,1,0],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,1,0,-1,0]] (target:=M5890) (by rfl) n5890
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1,0,-1] (by decide +kernel) (by rfl)
def M5947 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,2)]
theorem n5947 : R M5947 G := by
  apply branch u v required M5947 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0,1],[1,0,0,0,1,0,0,1],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,1,0,-1,0,1,-1],[0,0,0,0,0,0,0,1],[1,0,-1,0,1,0,0,1]] (target:=M5497) (by rfl) n5497
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M5957 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n5957 : R M5957 G := by
  apply branch u v required M5957 false P14
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,-1,1],[-1,1,-1,0,0,0,1],[-2,2,-2,0,0,-1,1],[0,0,0,0,0,0,1]] (target:=M5874) (by rfl) n5874
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,1],[-1,1,0,0,-1,1,1],[-1,1,0,0,-1,0,1],[0,0,0,0,0,0,1]] (target:=M5956) (by rfl) n5956
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
def M5964 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,2,0,0,2),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-4)]
theorem n5964 : R M5964 G := by
  apply branch u v required M5964 false P27
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,-1,1,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,0,2,-1,1,-1],[1,0,-1,0,1,0,1,-1],[0,0,0,0,0,0,1,0],[2,0,-2,0,2,-1,2,-1],[2,0,-2,0,2,-1,2,-2]] (target:=M3901) (by rfl) n3901
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M5973 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n5973 : R M5973 G := by
  exact symmetry u v required M5973 M1945 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-2,2,0,0],[-1,0,0,1,-1,1,0,0],[-1,0,1,0,-3,3,-1,0],[-1,1,0,0,-4,4,-1,0],[0,0,0,0,-4,3,0,0],[0,0,0,0,-4,3,0,1],[0,0,0,0,-5,4,0,0],[0,0,0,0,-5,5,-1,0]] (by rfl) n1945
def M5984 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,20)]
theorem n5984 : R M5984 G := by
  apply branch u v required M5984 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,7,-1,0,0,-6,0,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,2,0,0,-1,1,0,-1],[0,0,0,1,0,0,0,0,0],[1,0,1,0,1,-1,1,0,-1],[1,0,1,0,0,0,1,0,-1],[0,0,0,0,0,0,1,0,0],[1,0,1,0,0,-1,1,1,-1],[-1,0,-1,0,0,1,-1,0,1]] (target:=M5983) (by rfl) n5983
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,-1,1,1,0,0,0,1,-1],[0,0,0,1,0,0,0,0,0],[1,-1,0,1,1,0,0,1,-1],[1,-1,0,1,0,1,0,1,-1],[0,0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,0,2,-1],[-1,1,0,-1,0,0,0,-1,1]] (target:=M5983) (by rfl) n5983
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,6,0,0,-6,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,1,5,0,-6,0,6,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,0,3,0] (by decide +kernel) (by rfl)
def M5996 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n5996 : R M5996 G := by
  apply branch u v required M5996 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [3,4,0,-1,0,-2,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,0,3,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,1,0,1,1,-1,0],[1,-1,1,0,0,2,-1,0],[-1,1,-1,0,0,-1,1,1],[0,0,0,0,0,0,0,1]] (target:=M5956) (by rfl) n5956
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,-2,1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M6008 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,2,6),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,8),(0,0,0,0,0,0,0,10)]
theorem n6008 : R M6008 G := by
  apply branch u v required M6008 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-8,0,0,0,0,-4,10] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,0,0,-1,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M6007) (by rfl) n6007
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-9,8,0,0,0,-8,4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,0,-4,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,-2,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,-1,1,1,1,0,-1,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,1,0,-1,-1,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M6007) (by rfl) n6007
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,8,-8,-8,0,-4,10] (by decide +kernel) (by rfl)
def M6016 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,8,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n6016 : R M6016 G := by
  exact symmetry u v required M6016 M1750 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,2,0],[-1,0,0,1,-2,2,1,0],[-1,0,1,0,-1,1,0,0],[-1,1,0,0,-4,4,2,0],[0,0,0,0,-3,2,2,0],[0,0,0,0,-3,2,2,1],[0,0,0,0,-1,0,1,0],[0,0,0,0,-5,5,3,0]] (by rfl) n1750
def M6065 : List V := [(1,0,0,0,0,4,0,0),(0,1,0,0,0,6,0,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n6065 : R M6065 G := by
  exact symmetry u v required M6065 M762 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,-2,2,0,0],[-1,0,1,-1,1,0,0],[-1,1,0,-3,2,0,0],[0,0,0,-3,2,0,0],[0,0,0,-3,2,0,1],[0,0,0,-3,2,1,0],[0,0,0,-4,3,0,0]] (by rfl) n762
def M6077 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,0,4),(0,0,0,1,0,-2,2,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n6077 : R M6077 G := by
  exact symmetry u v required M6077 M2263 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (by rfl) n2263
def M6119 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-2,-2,6),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,0,0,-4)]
theorem n6119 : R M6119 G := by
  apply branch u v required M6119 false P18
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[0,0,0,0,0,1],[-1,0,0,-1,0,0]] (target:=M6096) (by rfl) n6096
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[-2,2,1,-2,0,-1],[-2,2,0,-1,0,-1],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M6112) (by rfl) n6112
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[-1,1,0,0,-1,0]] (target:=M6118) (by rfl) n6118
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M6133 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n6133 : R M6133 G := by
  apply branch u v required M6133 false P51
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,-1,1,0,0,0,1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[1,1,0,0,0,0,-1]] (target:=M6127) (by rfl) n6127
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M6144 : List V := [(1,0,0,0,0,4,0,2),(0,1,0,0,0,6,0,0),(0,0,1,0,0,8,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,10,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n6144 : R M6144 G := by
  apply branch u v required M6144 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,-1,-7,0,0,7,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-13,-1,0,-13,0,13,3,-13,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,-1,0,0,-11,11,-4,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0,0,-1],[0,0,1,0,0,0,0,0,0],[-1,1,-1,1,0,0,0,0,-1],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,1,-1,0,0,0,1,0,-1],[-1,1,-1,0,0,0,0,1,-1],[1,-1,1,0,0,0,0,0,1]] (target:=M6143) (by rfl) n6143
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [11,-12,0,11,0,0,-4,11,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [13,-14,0,0,13,0,3,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,1,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,-1,2,-3] (by decide +kernel) (by rfl)
def M6153 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,10,2)]
theorem n6153 : R M6153 G := by
  apply branch u v required M6153 false P112
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,3,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,-1,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,1,0,0,0,1,0],[-1,0,-1,0,0,0,0,1],[1,0,1,0,0,0,0,0]] (target:=M5382) (by rfl) n5382
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,2,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,3,0,-2] (by decide +kernel) (by rfl)
def M6159 : List V := [(1,0,0,0,0,0,4,-6),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-10),(0,0,0,0,0,0,6,-10)]
theorem n6159 : R M6159 G := by
  apply branch u v required M6159 false P54
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,1,-1,-1],[3,3,1,0,0,3,-3,-1],[0,0,0,1,0,0,0,0],[2,2,0,0,1,2,-2,-1],[2,2,0,0,0,3,-2,-1],[1,1,0,0,0,1,0,-1],[1,1,0,0,0,1,-1,0],[3,3,0,0,0,3,-3,-1]] (target:=M6158) (by rfl) n6158
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2] (by decide +kernel) (by rfl)
def M6167 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,8,-8),(0,0,1,0,0,2,6,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8)]
theorem n6167 : R M6167 G := by
  apply branch u v required M6167 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,1,0,0,0]] (target:=M6165) (by rfl) n6165
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[-1,1,1,-1,0,0,-1],[-1,1,0,0,0,0,-1],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,0],[1,-1,0,1,0,0,1],[2,-2,0,2,0,0,1]] (target:=M6166) (by rfl) n6166
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6182 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,2,0,2,-2),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n6182 : R M6182 G := by
  apply branch u v required M6182 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6180) (by rfl) n6180
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6181) (by rfl) n6181
def M6198 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,0,-4),(0,0,1,0,0,2,0,0),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n6198 : R M6198 G := by
  apply branch u v required M6198 false P14
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,-2,1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,2,-1,-1,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,-1,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,1,1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6192) (by rfl) n6192
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6197) (by rfl) n6197
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M6247 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n6247 : R M6247 G := by
  exact symmetry u v required M6247 M2538 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,-1],[-1,0,1,0,-1,1,0,0],[-1,0,0,1,-2,2,0,-1],[-1,1,0,0,-4,4,0,-2],[0,0,0,0,-3,2,0,-1],[0,0,0,0,-3,2,1,-1],[0,0,0,0,-5,4,0,-2],[0,0,0,0,-5,5,0,-3]] (by rfl) n2538
def M6262 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,-6)]
theorem n6262 : R M6262 G := by
  apply branch u v required M6262 false P23
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,-1,0,1,1,0,1,0],[1,-1,0,1,0,1,1,0],[0,0,0,0,0,0,1,0],[1,-1,0,1,0,0,1,1],[2,-2,0,2,0,0,2,1]] (target:=M6261) (by rfl) n6261
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,-2,2,2] (by decide +kernel) (by rfl)
def M6285 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,6),(0,0,0,0,2,2,0,4),(0,0,0,0,0,4,0,6),(0,0,0,0,0,0,2,2)]
theorem n6285 : R M6285 G := by
  apply branch u v required M6285 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,0,0,1],[1,0,0,1,0,0,0,1],[0,0,0,1,0,0,0,0],[1,0,-1,1,1,0,0,1],[1,0,-1,1,0,1,0,1],[1,0,-1,1,0,0,1,1],[0,0,0,0,0,0,0,1],[2,0,-2,2,0,0,1,2]] (target:=M6284) (by rfl) n6284
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M6335 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n6335 : R M6335 G := by
  apply branch u v required M6335 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-7,-7,1,-1,0,4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,0,1,-1],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,1,0],[-1,0,0,-1,0,1,0],[-2,0,0,-2,0,1,0],[0,0,0,0,0,0,1]] (target:=M6330) (by rfl) n6330
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,-1,1],[-1,1,-1,1,0,-1,2],[-1,1,-1,0,1,-1,2],[0,0,0,0,0,1,0],[-1,1,-1,0,0,-1,2],[0,0,0,0,0,0,1]] (target:=M6332) (by rfl) n6332
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,0,0],[-1,1,0,0,0,0,1],[-1,1,0,-1,1,0,1],[0,0,0,0,0,1,0],[-1,1,0,-1,0,0,1],[0,0,0,0,0,0,1]] (target:=M6334) (by rfl) n6334
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
def M6349 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,6,0,0,0),(0,0,0,1,8,0,0,-2),(0,0,0,0,10,0,0,-2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,0)]
theorem n6349 : R M6349 G := by
  apply branch u v required M6349 false P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,-1,1,1,0,0,0],[1,0,-1,1,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,1,0,0,0,0]] (target:=M6348) (by rfl) n6348
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
def M6357 : List V := [(1,0,0,0,0,2,2,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,2,0),(0,0,0,0,0,0,4,-2)]
theorem n6357 : R M6357 G := by
  apply branch u v required M6357 false P10
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,1,-4],[-1,1,1,0,-1,0,0,-1],[-2,2,0,1,-2,0,1,-3],[-1,1,0,0,0,0,0,-1],[-1,1,0,0,-1,1,0,-1],[-3,3,0,0,-3,0,2,-4],[-2,2,0,0,-2,0,1,-2],[-4,4,0,0,-4,0,2,-5]] (target:=M6355) (by rfl) n6355
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
def M6378 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,8,-10)]
theorem n6378 : R M6378 G := by
  apply branch u v required M6378 false P14
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,1,-1],[0,0,1,0,0,0,0,0],[-2,0,2,1,-2,0,2,-1],[-3,0,3,0,-2,0,3,-1],[-3,0,3,0,-3,1,3,-1],[-2,0,2,0,-2,0,3,-1],[-1,0,1,0,-1,0,1,0],[-4,0,4,0,-4,0,4,-1]] (target:=M6377) (by rfl) n6377
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,2,0,-1] (by decide +kernel) (by rfl)
def M6405 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,8,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,12,-2)]
theorem n6405 : R M6405 G := by
  apply branch u v required M6405 false P13
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,4,0,0,-3,0,-3,0],[-2,2,1,0,-2,0,-2,0],[-4,4,0,1,-4,0,-4,0],[-1,1,0,0,0,0,-1,0],[-3,3,0,0,-3,1,-3,0],[-2,2,0,0,-2,0,-1,0],[-5,5,0,0,-5,0,-5,1],[-6,6,0,0,-6,0,-6,1]] (target:=M5833) (by rfl) n5833
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,-3,0] (by decide +kernel) (by rfl)
def M6435 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2)]
theorem n6435 : R M6435 G := by
  apply branch u v required M6435 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0,-1],[0,0,1,0,0,0,0,0],[1,0,0,0,1,0,0,-1],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,1],[1,0,0,-1,1,0,0,-1]] (target:=M6434) (by rfl) n6434
def M6467 : List V := [(1,0,0,0,0,0,6,-8),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,8,-10),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-14)]
theorem n6467 : R M6467 G := by
  apply branch u v required M6467 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,1,-4,0,0,4,0,0],[-3,0,-2,0,0,3,0,0],[-5,0,-5,1,0,5,0,0],[-2,0,-2,0,1,2,0,0],[-3,0,-3,0,0,4,0,0],[-2,0,-2,0,0,2,1,0],[-7,0,-7,0,0,7,0,1],[-1,0,-1,0,0,1,0,0]] (target:=M6466) (by rfl) n6466
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M6478 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n6478 : R M6478 G := by
  apply branch u v required M6478 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,-27,0,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-1,0,27,0,-27,0,27,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,0,9,-9,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,-1,0,0]] (target:=M6434) (by rfl) n6434
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,-9,0,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,0,0,-27,0,0,0,-18] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,8,0,0,-8,8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-1,-8,8,0,0,-8,4] (by decide +kernel) (by rfl)
def M6489 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,-14)]
theorem n6489 : R M6489 G := by
  apply branch u v required M6489 false P57
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,-1,1,0,0,1,-1],[-1,0,-1,0,1,0,1,-1],[-1,0,-1,0,0,1,1,-1],[0,0,0,0,0,0,1,0],[-2,0,-2,0,0,0,2,-1],[-1,0,-1,0,0,0,1,-1]] (target:=M6487) (by rfl) n6487
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M6505 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-6)]
theorem n6505 : R M6505 G := by
  apply branch u v required M6505 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,3,-3,0,0,0,0],[-1,0,2,-1,0,0,0,0],[-2,0,2,-1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,-1,0,1,0,0],[-3,0,3,-3,0,0,1,0],[-3,0,3,-3,0,0,0,1],[-4,0,4,-4,0,0,0,1]] (target:=M5470) (by rfl) n5470
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M6526 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-8)]
theorem n6526 : R M6526 G := by
  apply branch u v required M6526 false P29
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,1,0,0,0,0,0],[0,0,0,0,0,0,1,0],[1,0,1,0,0,-1,0,1],[1,0,1,0,0,-1,0,0]] (target:=M5262) (by rfl) n5262
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
def M6536 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n6536 : R M6536 G := by
  exact symmetry u v required M6536 M2538 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-3,3,-1,0],[-1,0,0,1,-1,1,0,0],[-1,0,1,0,-2,2,-1,0],[-1,1,0,0,-4,4,-2,0],[0,0,0,0,-3,2,-1,0],[0,0,0,0,-3,2,-1,1],[0,0,0,0,-5,4,-2,0],[0,0,0,0,-5,5,-3,0]] (by rfl) n2538
def M6551 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,12),(0,0,1,0,0,0,0,16),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,16),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,20)]
theorem n6551 : R M6551 G := by
  apply branch u v required M6551 false P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,0,2,0,0,0,0,0,-1],[1,0,1,1,0,0,0,0,-1],[1,0,1,0,1,0,0,0,-1],[1,0,1,0,0,1,0,0,-1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,0,0,0,1]] (target:=M6550) (by rfl) n6550
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-7,0,0,6,0,-6,6,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,0,1,1,-1,1,0,-1,-1],[-1,0,0,2,-1,1,0,-1,-1],[-1,0,0,1,0,1,0,-1,-1],[-1,0,0,1,-1,2,0,-1,-1],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[1,0,0,-1,1,-1,0,1,1]] (target:=M6550) (by rfl) n6550
def M6603 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,2,0,2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n6603 : R M6603 G := by
  apply branch u v required M6603 false P54
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,1],[0,0,0,1,0,0],[-1,0,-1,0,1,1],[1,0,1,0,0,-1],[0,0,0,0,0,1]] (target:=M6587) (by rfl) n6587
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[1,-1,0,0,1,0],[0,0,0,0,0,1]] (target:=M6601) (by rfl) n6601
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M6632 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n6632 : R M6632 G := by
  exact symmetry u v required M6632 M1316 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,2,-1],[0,0,0,1,0,0,4,-2],[0,1,0,0,0,0,3,-2],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,3,-2],[0,0,0,0,0,0,3,-1],[0,0,0,0,0,1,4,-2],[0,0,0,0,0,0,5,-2]] (by rfl) n1316
def M6643 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,2,4),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,6,-4)]
theorem n6643 : R M6643 G := by
  apply branch u v required M6643 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,0,-1],[0,0,1,0,0,0,0,0],[-1,0,0,0,0,0,0,0],[1,0,0,1,1,0,0,-1],[2,0,0,2,0,1,0,-1],[1,0,0,1,0,0,1,-1],[1,0,0,1,0,0,0,0],[3,0,0,3,0,0,0,-1]] (target:=M6261) (by rfl) n6261
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,0,4,4,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-4,4,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,-2,0,2] (by decide +kernel) (by rfl)
def M6656 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,10,-8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-12)]
theorem n6656 : R M6656 G := by
  exact symmetry u v required M6656 M4284 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,2,-1],[0,0,0,1,0,1,-1],[0,1,0,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,0,1,0,-1],[0,0,0,0,0,2,-1],[0,0,0,0,0,3,-1]] (by rfl) n4284
def M6664 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,6)]
theorem n6664 : R M6664 G := by
  apply branch u v required M6664 false P62
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0,-1,0,0],[1,0,0,1,0,-1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[1,0,-1,1,0,-1,1,0],[0,0,0,0,0,0,0,1],[1,0,-1,1,0,-1,0,0]] (target:=M5470) (by rfl) n5470
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M6682 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,14),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,18),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,20)]
theorem n6682 : R M6682 G := by
  apply branch u v required M6682 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,-1,2,0,0,0,1,0,-2],[1,-1,1,1,0,0,1,0,-2],[0,0,0,0,1,0,0,0,0],[1,-1,1,0,0,1,1,0,-2],[1,-1,1,0,0,0,2,0,-2],[0,0,0,0,0,0,0,1,0],[-1,1,-1,0,0,0,-1,0,2]] (target:=M6681) (by rfl) n6681
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,7,-8,0,0,8,-8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-9,0,8,0,-8,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-4,4] (by decide +kernel) (by rfl)
def M6690 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n6690 : R M6690 G := by
  apply branch u v required M6690 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-13,-1,-13,0,0,13,-13,3,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-19,-1,0,-19,0,19,0,-11,6] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,0,-1],[-1,0,1,0,-1,1,0,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,0,0,0,-1,1,1,0,-1],[-1,0,0,0,-1,1,0,1,-1],[1,0,0,0,1,-1,0,0,1]] (target:=M4726) (by rfl) n4726
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [11,-12,11,0,0,0,11,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,10,0,-11,0,0,0,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-23,22,0,0,-23,0,0,5,-25] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,-2,3] (by decide +kernel) (by rfl)
def M6711 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,10)]
theorem n6711 : R M6711 G := by
  exact symmetry u v required M6711 M1750 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,0,-3,3,0,2],[-1,0,1,0,-2,2,0,1],[-1,0,0,1,-1,1,0,0],[-1,1,0,0,-4,4,0,2],[0,0,0,0,-3,2,0,2],[0,0,0,0,-3,2,1,2],[0,0,0,0,-1,0,0,1],[0,0,0,0,-5,5,0,3]] (by rfl) n1750
def M6764 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-4)]
theorem n6764 : R M6764 G := by
  apply branch u v required M6764 false P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,1,0,1,-1,0,0,-1],[-1,1,0,0,0,0,0,-1],[-1,1,0,0,-1,1,0,-1],[-1,1,0,0,-1,0,1,-1],[-1,1,0,0,-1,0,0,0],[-1,1,0,0,-1,0,0,-1]] (target:=M6763) (by rfl) n6763
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,2,0,-2] (by decide +kernel) (by rfl)
#print axioms n5868
end Sun34.PaperC.Five
