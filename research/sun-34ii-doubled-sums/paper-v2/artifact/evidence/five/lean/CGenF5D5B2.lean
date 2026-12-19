import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M2711 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,8,-10),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-12)]
theorem n2711 : R M2711 G := by
  apply branch u v required M2711 false P18
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,0,0,0],[-2,0,1,0,-2,0,0,0],[-5,0,0,1,-5,0,0,0],[-1,0,0,0,0,0,0,0],[-3,0,0,0,-3,1,0,0],[-3,0,0,0,-3,0,1,0],[-6,0,0,0,-6,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M2710) (by rfl) n2710
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,3,-3] (by decide +kernel) (by rfl)
def M2723 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,4,0,-4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,6,0,-4),(0,0,0,0,0,0,2,0)]
theorem n2723 : R M2723 G := by
  apply branch u v required M2723 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,-2,0,0,1,0],[-2,2,1,-2,0,0,1,0],[-1,1,0,0,0,0,0,0],[-2,2,0,-2,1,0,1,0],[-1,1,0,-1,0,1,0,0],[-1,1,0,-1,0,0,1,0],[0,0,0,0,0,0,0,1],[-3,3,0,-3,0,0,2,0]] (target:=M2722) (by rfl) n2722
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2734 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,4)]
theorem n2734 : R M2734 G := by
  apply branch u v required M2734 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,-4,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,0,24,0,0,0,-4,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [48,-1,0,0,48,0,48,-28,-24] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,4,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-32,31,0,-32,0,0,0,-12,-16] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,-1,0,0,2,0,1,0,-1],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,-1,0,1]] (target:=M2733) (by rfl) n2733
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-48,-1,48,-48,0,48,0,-28,-24] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-24,-1,24,0,-24,24,-24,-4,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,8,-8,0,-8,4,8] (by decide +kernel) (by rfl)
def M2748 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2748 : R M2748 G := by
  apply branch u v required M2748 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,1,-1],[-2,0,0,0,-1,2,-1],[-1,0,0,0,-1,2,-1],[-1,0,0,0,-1,1,0],[-2,0,0,0,-2,2,-1]] (target:=M2746) (by rfl) n2746
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,1] (by decide +kernel) (by rfl)
def M2757 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-6,8),(0,0,1,0,0,0,-10,12),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2757 : R M2757 G := by
  apply branch u v required M2757 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0]] (target:=M2755) (by rfl) n2755
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-2] (by decide +kernel) (by rfl)
def M2785 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,2,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,0,10)]
theorem n2785 : R M2785 G := by
  apply branch u v required M2785 false P16
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-8,0,-8,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,0,-4,4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,-1,1,0,0,0,0,1],[0,0,0,0,0,0,0,1]] (target:=M2782) (by rfl) n2782
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,8,-8,8,-8,4] (by decide +kernel) (by rfl)
def M2793 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,8,-4,0),(0,0,0,1,0,6,-4,0),(0,0,0,0,2,8,-4,0),(0,0,0,0,0,10,-4,0),(0,0,0,0,0,0,0,2)]
theorem n2793 : R M2793 G := by
  apply branch u v required M2793 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,1,1,0,0,1,-1,0],[2,2,0,1,0,2,-2,0],[2,2,0,0,1,2,-2,0],[2,2,0,0,0,3,-2,0],[2,2,0,0,0,2,-1,0],[1,1,0,0,0,1,-1,0],[0,0,0,0,0,0,0,1]] (target:=M2790) (by rfl) n2790
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2802 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,0),(0,0,0,0,2,0,6,-2),(0,0,0,0,0,2,6,-2),(0,0,0,0,0,0,12,-2)]
theorem n2802 : R M2802 G := by
  apply branch u v required M2802 false P38
  apply ten
  · exact castRows u v required _ [[3,4,0,0,0,-3,0,0],[2,2,1,0,0,-2,0,0],[1,1,0,1,0,-1,0,0],[4,4,0,0,1,-4,0,0],[3,3,0,0,0,-2,0,0],[3,3,0,0,0,-3,1,0],[5,5,0,0,0,-5,0,1],[6,6,0,0,0,-6,0,1]] (target:=M2800) (by rfl) n2800
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M2902 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n2902 : R M2902 G := by
  apply branch u v required M2902 false P27
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,1,0,0,0,0],[0,0,0,0,0,1]] (target:=M2868) (by rfl) n2868
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2883) (by rfl) n2883
  · exact castRows u v required _ [[1,0,1,0,0,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,1,0,1,1],[-1,1,-1,0,0,-1],[0,0,0,0,0,1]] (target:=M2897) (by rfl) n2897
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M2930 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2930 : R M2930 G := by
  apply branch u v required M2930 false P27
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,-1,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2924) (by rfl) n2924
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[1,-1,0,0,1,0,0],[0,0,0,0,0,0,1]] (target:=M2929) (by rfl) n2929
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M2954 : List V := [(1,0,0,0,0,6,0,-4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,10,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n2954 : R M2954 G := by
  apply branch u v required M2954 false P38
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,4,0,-4,1,0],[3,0,1,3,0,-3,1,0],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[1,0,0,1,0,0,0,0],[2,0,0,2,0,-2,1,0],[5,0,0,5,0,-5,2,1],[5,0,0,5,0,-5,2,0]] (target:=M2951) (by rfl) n2951
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,3,0,0,0,2,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M2976 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,-4,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2976 : R M2976 G := by
  apply branch u v required M2976 false P56
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0],[-1,0,1,-1,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,0,0],[2,0,0,2,0,1,0],[1,0,0,1,0,0,0],[0,0,0,0,0,0,1]] (target:=M2973) (by rfl) n2973
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M3024 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-4,0,0)]
theorem n3024 : R M3024 G := by
  apply branch u v required M3024 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,-1,1,0,0,1],[2,-2,2,0,0,1]] (target:=M3010) (by rfl) n3010
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M3019) (by rfl) n3019
  · exact castRows u v required _ [[-1,2,0,0,-1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,0],[-2,2,0,0,-2,-1]] (target:=M3022) (by rfl) n3022
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M3022) (by rfl) n3022
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,1],[-1,0,1,0,-1,0]] (target:=M3023) (by rfl) n3023
  · exact castRows u v required _ [[-1,1,0,1,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,0,1,-1,1],[-2,0,0,2,-2,1]] (target:=M3010) (by rfl) n3010
def M3077 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-4,0,0)]
theorem n3077 : R M3077 G := by
  apply branch u v required M3077 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,1,0,0,1,-1],[1,1,0,0,0,0],[1,1,0,0,0,-1]] (target:=M3045) (by rfl) n3045
  · exact castRows u v required _ [[1,1,1,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,-1],[1,0,1,0,0,0],[2,0,2,0,0,-1]] (target:=M3057) (by rfl) n3057
  · exact castRows u v required _ [[1,1,0,1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,0,1,1,-1],[1,0,0,1,0,0],[2,0,0,2,0,-1]] (target:=M3066) (by rfl) n3066
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M3066) (by rfl) n3066
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M3057) (by rfl) n3057
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,0],[-1,0,1,-1,0,1],[-1,0,1,-1,0,0]] (target:=M3076) (by rfl) n3076
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
def M3117 : List V := [(1,0,0,0,0,6,-4,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,8,-8,0)]
theorem n3117 : R M3117 G := by
  apply branch u v required M3117 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,2,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[2,0,0,2,1,0],[4,0,0,4,0,1],[1,0,0,1,0,0]] (target:=M3097) (by rfl) n3097
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[2,-2,0,2,1,1],[3,-3,0,3,0,2],[2,-2,0,2,0,1]] (target:=M3107) (by rfl) n3107
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[3,0,-3,3,0,1],[4,0,-4,4,0,1]] (target:=M3109) (by rfl) n3109
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,1,-1,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3116) (by rfl) n3116
def M3123 : List V := [(1,0,0,0,0,6,-4,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,8,-8,0)]
theorem n3123 : R M3123 G := by
  apply branch u v required M3123 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-2,0,0,2,-1,-2,1],[-2,0,0,2,-2,-1,1],[-1,0,0,1,-1,-1,1],[-2,0,0,2,-2,-2,1]] (target:=M3122) (by rfl) n3122
def M3130 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n3130 : R M3130 G := by
  apply branch u v required M3130 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[2,-2,2,0,1,1,-2],[1,-1,1,0,0,1,-1],[2,-2,2,0,0,1,-1],[2,-2,2,0,0,1,-2]] (target:=M3125) (by rfl) n3125
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-2,2,0,0,-1,-1,2],[-1,1,0,0,-1,0,1],[-2,2,0,0,-2,-1,3],[-2,2,0,0,-2,-1,2]] (target:=M3125) (by rfl) n3125
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-1,0,1,0,-1,0,1],[-1,0,1,0,-1,0,0]] (target:=M3129) (by rfl) n3129
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M3133 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n3133 : R M3133 G := by
  exact symmetry u v required M3133 M3076 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,-1],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n3076
def M3157 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,0,-2)]
theorem n3157 : R M3157 G := by
  apply branch u v required M3157 false P29
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,1],[0,0,0,0,0,0,1],[1,0,0,0,1,-1,1]] (target:=M3154) (by rfl) n3154
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M3168 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-2,-2)]
theorem n3168 : R M3168 G := by
  apply branch u v required M3168 false P75
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,0,-1],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,1,0,0,0,1,-1],[1,1,0,0,0,0,0],[2,2,0,0,0,0,-1]] (target:=M3164) (by rfl) n3164
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,-1] (by decide +kernel) (by rfl)
def M3179 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,0,-4)]
theorem n3179 : R M3179 G := by
  apply branch u v required M3179 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3172) (by rfl) n3172
  · exact castRows u v required _ [[-1,2,-1,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[-1,1,-1,0,1,0],[-1,1,-1,0,0,1],[-2,2,-2,0,0,1]] (target:=M3173) (by rfl) n3173
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3177) (by rfl) n3177
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M3192 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n3192 : R M3192 G := by
  apply branch u v required M3192 false P30
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,0],[1,0,2,0,0,-1,0,0],[0,0,0,1,0,0,0,0],[2,0,2,0,1,-2,0,0],[2,0,2,0,0,-1,0,0],[2,0,2,0,0,-2,1,0],[3,0,3,0,0,-3,0,1],[1,0,1,0,0,-1,0,0]] (target:=M3188) (by rfl) n3188
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M3195 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n3195 : R M3195 G := by
  exact symmetry u v required M3195 M827 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0],[0,0,0,1,0,-1],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n827
def M3224 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n3224 : R M3224 G := by
  apply branch u v required M3224 false P38
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,0],[-2,0,1,-2,0,1,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[2,0,0,2,0,-1,0],[0,0,0,0,0,0,1]] (target:=M3221) (by rfl) n3221
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
def M3230 : List V := [(1,0,0,0,0,-2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3230 : R M3230 G := by
  apply branch u v required M3230 false P74
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[-2,-2,0,0,1,0,2],[1,1,0,0,0,1,-1],[-1,-1,0,0,0,0,1],[0,0,0,0,0,0,1]] (target:=M3225) (by rfl) n3225
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
def M3244 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-4,2)]
theorem n3244 : R M3244 G := by
  apply branch u v required M3244 false P74
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,1],[2,2,0,0,0,-1,0]] (target:=M3239) (by rfl) n3239
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,1,0] (by decide +kernel) (by rfl)
def M3245 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-4,2)]
theorem n3245 : R M3245 G := by
  exact symmetry u v required M3245 M859 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,-1],[0,0,0,1,0,-2],[0,1,0,0,0,1],[0,0,1,0,0,0],[0,0,0,0,1,1],[0,0,0,0,0,1]] (by rfl) n859
def M3282 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,2,-2,0),(0,0,0,0,0,4,-4,0)]
theorem n3282 : R M3282 G := by
  apply branch u v required M3282 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3262) (by rfl) n3262
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M3277) (by rfl) n3277
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,1],[1,-1,0,0,2,-1],[2,-2,0,0,2,-1],[1,-1,0,0,1,-1]] (target:=M3278) (by rfl) n3278
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M3279) (by rfl) n3279
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M3281) (by rfl) n3281
def M3300 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n3300 : R M3300 G := by
  apply branch u v required M3300 false P33
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0,0],[2,0,1,0,2,-2,0,0],[0,0,0,1,0,0,0,0],[1,0,0,0,2,-1,0,0],[2,0,0,0,2,-1,0,0],[1,0,0,0,1,-1,1,0],[3,0,0,0,3,-3,0,1],[1,0,0,0,1,-1,0,0]] (target:=M3298) (by rfl) n3298
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M3328 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,2,-4,2),(0,0,0,0,0,4,-6,4)]
theorem n3328 : R M3328 G := by
  apply branch u v required M3328 false P25
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[3,-3,1,0,3,0,1],[2,-2,0,1,2,0,1],[2,-2,0,0,3,0,1],[-1,1,0,0,-1,1,-1],[-3,3,0,0,-3,0,-1],[-2,2,0,0,-2,0,-1]] (target:=M3326) (by rfl) n3326
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M3348 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-6),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n3348 : R M3348 G := by
  apply branch u v required M3348 false P43
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[1,0,1,0,0,-1,0]] (target:=M3345) (by rfl) n3345
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1] (by decide +kernel) (by rfl)
def M3364 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,6,-4,-2)]
theorem n3364 : R M3364 G := by
  apply branch u v required M3364 false P56
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[2,0,1,2,0,0,-1],[0,0,0,1,0,0,0],[1,0,0,1,1,0,-1],[2,0,0,2,0,1,-1],[1,0,0,1,0,0,0],[3,0,0,3,0,0,-1]] (target:=M3361) (by rfl) n3361
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3384 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,2,0),(0,0,0,0,4,-4,0,0)]
theorem n3384 : R M3384 G := by
  apply branch u v required M3384 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[1,0,0,0,1,0],[2,0,0,0,2,-1]] (target:=M3010) (by rfl) n3010
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[0,0,0,0,0,1],[1,-1,0,0,1,0]] (target:=M2984) (by rfl) n2984
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,-1,1,-1],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M3381) (by rfl) n3381
  · exact castRows u v required _ [[1,1,-1,0,1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[-1,0,1,0,-1,1],[-2,0,2,0,-2,1]] (target:=M3382) (by rfl) n3382
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,-1,1],[0,0,0,1,0,0],[1,0,0,-1,2,-1],[2,0,0,-2,2,-1],[1,0,0,-1,1,-1]] (target:=M3383) (by rfl) n3383
def M3414 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-4,-2)]
theorem n3414 : R M3414 G := by
  apply branch u v required M3414 false P58
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[2,0,1,2,0,0,-1],[0,0,0,1,0,0,0],[1,0,0,1,1,0,-1],[2,0,0,2,0,1,-1],[1,0,0,1,0,0,0],[3,0,0,3,0,0,-1]] (target:=M3411) (by rfl) n3411
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M3434 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n3434 : R M3434 G := by
  exact symmetry u v required M3434 M2961 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n2961
def M3499 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,-4,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,-6,2)]
theorem n3499 : R M3499 G := by
  apply branch u v required M3499 false P23
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,2,1],[1,0,0,0,1,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,1,1],[2,0,-2,0,2,2,1]] (target:=M3498) (by rfl) n3498
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,1,-1] (by decide +kernel) (by rfl)
def M3527 : List V := [(1,0,0,0,0,-2,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,0,4,-2)]
theorem n3527 : R M3527 G := by
  apply branch u v required M3527 false P57
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[1,0,-1,0,1,1,0],[-1,0,1,0,-1,0,1],[0,0,0,0,0,0,1]] (target:=M3526) (by rfl) n3526
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M3539 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,2,6,-4)]
theorem n3539 : R M3539 G := by
  apply branch u v required M3539 false P81
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-3,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,-2],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,-1],[-2,0,2,0,-2,1,2],[2,0,-2,0,2,0,-1],[1,0,-1,0,1,0,-1]] (target:=M3538) (by rfl) n3538
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M3549 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,0),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,2)]
theorem n3549 : R M3549 G := by
  apply branch u v required M3549 false P9
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,-1,1],[1,-1,1,1,0,-1,1],[0,0,0,1,0,0,0],[1,-1,0,1,1,-1,1],[-1,1,0,-1,0,1,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3547) (by rfl) n3547
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M3574 : List V := [(1,0,0,0,0,0,8,-4),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,10,-4)]
theorem n3574 : R M3574 G := by
  apply branch u v required M3574 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,2,0,0],[1,-1,2,0,0,1,0,0],[0,0,0,1,0,0,0,0],[1,-1,1,0,1,1,0,0],[0,0,0,0,0,1,0,0],[1,-1,1,0,0,1,1,0],[2,-2,2,0,0,2,0,1],[1,-1,1,0,0,1,0,0]] (target:=M2099) (by rfl) n2099
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,-2,2] (by decide +kernel) (by rfl)
def M3595 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-6,4),(0,0,0,0,0,4,2,-4)]
theorem n3595 : R M3595 G := by
  apply branch u v required M3595 false P81
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M3590) (by rfl) n3590
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,0,-3,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,0,2,0,0],[2,0,-1,0,2,0,0],[0,0,0,1,0,0,0],[1,0,-1,0,2,0,0],[-2,0,2,0,-2,1,0],[2,0,-2,0,2,0,1],[1,0,-1,0,1,0,0]] (target:=M3594) (by rfl) n3594
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M3607 : List V := [(1,0,0,0,0,0,4,-4),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,6,-4)]
theorem n3607 : R M3607 G := by
  apply branch u v required M3607 false P99
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,0,1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,1,-1,2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,1,-1,-1],[2,0,-1,0,2,2,-2,-1],[2,0,-2,1,2,2,-2,-1],[2,0,-2,0,3,2,-2,-1],[2,0,-2,0,2,3,-2,-1],[0,0,0,0,0,0,1,0],[1,0,-1,0,1,1,-1,0],[3,0,-3,0,3,3,-3,-1]] (target:=M3606) (by rfl) n3606
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,-2,0,2] (by decide +kernel) (by rfl)
def M3661 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n3661 : R M3661 G := by
  apply branch u v required M3661 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,1],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3645) (by rfl) n3645
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,1,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M3659) (by rfl) n3659
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M3704 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,4,0,2,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3704 : R M3704 G := by
  apply branch u v required M3704 false P62
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,-1,-1],[1,0,0,2,0,-1,-1],[1,0,0,1,1,-1,-1],[2,0,0,2,0,-1,-1],[1,0,0,1,0,-1,0],[2,0,0,2,0,-2,-1]] (target:=M3692) (by rfl) n3692
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,-1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[3,0,-3,3,1,0,0],[1,0,-1,1,0,1,0],[2,0,-2,2,0,0,1],[1,0,-1,1,0,0,0]] (target:=M3695) (by rfl) n3695
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M3703) (by rfl) n3703
def M3783 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,0,4,-4,0)]
theorem n3783 : R M3783 G := by
  apply branch u v required M3783 false P10
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,0],[0,0,0,0,0,1]] (target:=M3765) (by rfl) n3765
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,2,0,0,-1],[-1,1,-1,1,0,1],[0,0,0,0,1,0],[2,-2,2,0,0,-1],[1,-1,1,0,0,-1]] (target:=M3768) (by rfl) n3768
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M3778) (by rfl) n3778
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[0,0,0,0,0,1]] (target:=M3781) (by rfl) n3781
  · exact castRows u v required _ [[1,1,-1,0,1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M3782) (by rfl) n3782
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,1] (by decide +kernel) (by rfl)
def M3789 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,0,4,-4,0)]
theorem n3789 : R M3789 G := by
  apply branch u v required M3789 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,1,0],[0,0,0,1,0,0],[-2,0,0,0,-1,-1],[1,0,0,0,1,1],[2,0,0,0,2,1]] (target:=M3786) (by rfl) n3786
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[-2,0,2,-2,1,-1],[1,0,-1,1,0,1],[2,0,-2,2,0,1]] (target:=M3786) (by rfl) n3786
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,1] (by decide +kernel) (by rfl)
def M3849 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n3849 : R M3849 G := by
  apply branch u v required M3849 false P75
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,0],[-1,0,1,1,-1,-1,0],[0,0,0,1,0,0,0],[-2,0,0,2,-1,-1,0],[-1,0,0,1,-1,0,0],[0,0,0,0,0,0,1],[-2,0,0,2,-2,-1,0]] (target:=M3848) (by rfl) n3848
def M3871 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-4,0),(0,0,0,0,0,8,-6,0)]
theorem n3871 : R M3871 G := by
  apply branch u v required M3871 false P26
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,0],[-3,3,-2,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,0],[-2,2,-2,0,0,1,0],[-3,3,-3,0,0,0,1],[-4,4,-4,0,0,0,1]] (target:=M3870) (by rfl) n3870
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
#print axioms n2711
end Sun34.PaperC.Five
