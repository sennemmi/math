import CGenF5Perms
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8590 : List V := [(1,0,0,0,0,0,0,10),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,12)]
theorem n8590 : R M8590 G := by
  apply branch u v required M8590 false P28
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,-2,0,0,-1,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,5,0,0,-5,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,2,-1,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,2,0,-2,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,0,-5,0,0,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,-5,5,0,0,5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-2,0,1,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,-5,5,0,-5,5,0] (by decide +kernel) (by rfl)
def M8594 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,12)]
theorem n8594 : R M8594 G := by
  apply branch u v required M8594 false P25
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
def M8609 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,10),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,12)]
theorem n8609 : R M8609 G := by
  apply branch u v required M8609 false P27
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,4,0,0,-4,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,4,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,0,4,0,4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,-2,0,2] (by decide +kernel) (by rfl)
def M8610 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,10),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,8),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,12)]
theorem n8610 : R M8610 G := by
  apply branch u v required M8610 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,-2,2,0,0] (by decide +kernel) (by rfl)
def M8627 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,-6),(0,0,1,0,2,2,0,-8),(0,0,0,1,2,0,0,-2),(0,0,0,0,4,2,0,-8),(0,0,0,0,0,4,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n8627 : R M8627 G := by
  apply branch u v required M8627 false P84
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,2,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,2,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,-1,2,0] (by decide +kernel) (by rfl)
def M8635 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,-2),(0,0,1,0,2,2,0,-4),(0,0,0,1,2,0,0,-2),(0,0,0,0,4,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,0)]
theorem n8635 : R M8635 G := by
  apply branch u v required M8635 false P67
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
def M8640 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,8,2),(0,0,0,1,0,0,12,4),(0,0,0,0,2,0,8,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,14,4)]
theorem n8640 : R M8640 G := by
  apply branch u v required M8640 false P17
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,-2,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-2,0,3,-1,-2,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M8695 : List V := [(1,0,0,0,0,4,0,-4),(0,1,0,0,0,6,0,-6),(0,0,1,0,0,2,0,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,-6),(0,0,0,0,0,8,0,-10),(0,0,0,0,0,0,2,-2)]
theorem n8695 : R M8695 G := by
  apply branch u v required M8695 false P27
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M8710 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,-2,2),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,4)]
theorem n8710 : R M8710 G := by
  apply branch u v required M8710 false P37
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,-2,0,0,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,2,0,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,-2,1,0,2,0] (by decide +kernel) (by rfl)
def M8713 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,2),(0,0,1,0,0,-2,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n8713 : R M8713 G := by
  apply branch u v required M8713 false P31
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
def M8745 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,8),(0,0,1,0,0,2,0,10),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,10),(0,0,0,0,0,0,2,2)]
theorem n8745 : R M8745 G := by
  apply branch u v required M8745 false P82
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,-1,0] (by decide +kernel) (by rfl)
def M8766 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,0,4),(0,0,1,0,0,2,0,0),(0,0,0,1,0,2,0,2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-2),(0,0,0,0,0,0,2,0)]
theorem n8766 : R M8766 G := by
  apply branch u v required M8766 false P14
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M8779 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,2)]
theorem n8779 : R M8779 G := by
  apply branch u v required M8779 false P28
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M8793 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,12)]
theorem n8793 : R M8793 G := by
  apply branch u v required M8793 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,0,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,0,4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,0,-4,4,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,0,-4,0,4] (by decide +kernel) (by rfl)
def M8801 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,-2)]
theorem n8801 : R M8801 G := by
  apply branch u v required M8801 false P97
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,2,-1] (by decide +kernel) (by rfl)
def M8804 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,2,2),(0,0,0,0,0,4,2,2),(0,0,0,0,0,0,4,0)]
theorem n8804 : R M8804 G := by
  apply branch u v required M8804 false P81
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,-1,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,0,2,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
def M8811 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,2,0,8),(0,0,0,0,0,4,0,8),(0,0,0,0,0,0,2,2)]
theorem n8811 : R M8811 G := by
  apply branch u v required M8811 false P100
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M8813 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,2,2),(0,0,0,0,0,4,2,2),(0,0,0,0,0,0,4,0)]
theorem n8813 : R M8813 G := by
  apply branch u v required M8813 false P97
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M8833 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4),(0,0,0,0,0,0,8,-4)]
theorem n8833 : R M8833 G := by
  apply branch u v required M8833 false P15
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
def M8837 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,6,-6),(0,0,0,0,0,0,8,-4)]
theorem n8837 : R M8837 G := by
  apply branch u v required M8837 false P45
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M8858 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-6)]
theorem n8858 : R M8858 G := by
  apply branch u v required M8858 false P53
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,0,0] (by decide +kernel) (by rfl)
def M8871 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n8871 : R M8871 G := by
  apply branch u v required M8871 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M8889 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,12,-12)]
theorem n8889 : R M8889 G := by
  apply branch u v required M8889 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1,0,0] (by decide +kernel) (by rfl)
def M8905 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,4,0,2),(0,0,0,1,0,4,0,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,6,0,4),(0,0,0,0,0,0,2,0)]
theorem n8905 : R M8905 G := by
  apply branch u v required M8905 false P103
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,2,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,0,-2,-1,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,-3,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-2,0,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,1,-3] (by decide +kernel) (by rfl)
def M8927 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,6,-6),(0,0,0,0,2,0,4,-4),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,8,-6)]
theorem n8927 : R M8927 G := by
  apply branch u v required M8927 false P110
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M8930 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,10,-8),(0,0,0,0,2,0,8,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,12,-8)]
theorem n8930 : R M8930 G := by
  apply branch u v required M8930 false P119
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
def M8953 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,26),(0,0,1,0,0,0,0,22),(0,0,0,1,0,0,0,10),(0,0,0,0,2,0,0,26),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,28)]
theorem n8953 : R M8953 G := by
  apply branch u v required M8953 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,7,-1,0,0,-6,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,5,0,-5,0,5,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-6,0,0,5,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,6,0,0,-6,6,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-18,1,17,0,-18,0,18,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,0,-6,6] (by decide +kernel) (by rfl)
def M8956 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,12),(0,0,0,0,2,0,0,12),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,14)]
theorem n8956 : R M8956 G := by
  apply branch u v required M8956 false P27
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,-3,0,4] (by decide +kernel) (by rfl)
def M8961 : List V := [(1,0,0,0,0,2,0,4),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,2,0,4),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n8961 : R M8961 G := by
  apply branch u v required M8961 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,-2,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,1,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-1,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M8965 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,10,-8),(0,0,1,0,0,0,12,-10),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,8,-10),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,14,-14)]
theorem n8965 : R M8965 G := by
  apply branch u v required M8965 false P17
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,-5,-1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,5,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,0,4,4,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-5,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,7,-1,0,-6,-6,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,-4,4,-2] (by decide +kernel) (by rfl)
def M8970 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,4,2,-8),(0,0,0,0,0,6,0,-6),(0,0,0,0,0,0,4,-4)]
theorem n8970 : R M8970 G := by
  apply branch u v required M8970 false P14
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,-4,0,-4,3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-1,0,-4,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M8973 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-6)]
theorem n8973 : R M8973 G := by
  apply branch u v required M8973 false P38
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M8985 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,12,0),(0,0,0,0,0,0,0,4)]
theorem n8985 : R M8985 G := by
  apply branch u v required M8985 false P60
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,3,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [3,0,0,3,-1,3,-3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,3,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,3,-3,0,-1,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,3,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,0,3,0,-4,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,-4,0,0,6] (by decide +kernel) (by rfl)
def M9011 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,8,-4),(0,0,1,0,0,0,10,-4),(0,0,0,1,0,0,12,-6),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,14,-6)]
theorem n9011 : R M9011 G := by
  apply branch u v required M9011 false P61
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,2,0,-1] (by decide +kernel) (by rfl)
def M9012 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,2,4,-4),(0,0,0,0,0,4,6,-6),(0,0,0,0,0,0,8,-4)]
theorem n9012 : R M9012 G := by
  apply branch u v required M9012 false P63
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
def M9035 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,6,0,-6),(0,0,0,0,0,0,4,-4)]
theorem n9035 : R M9035 G := by
  apply branch u v required M9035 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,4,0,0,-2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,5,-5,0,0,0,-2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,-4,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,-1,8,-8,-8,2,-4] (by decide +kernel) (by rfl)
def M9064 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,4)]
theorem n9064 : R M9064 G := by
  apply branch u v required M9064 false P7
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,1,-1,0] (by decide +kernel) (by rfl)
def M9089 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n9089 : R M9089 G := by
  apply branch u v required M9089 false P7
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
def M9109 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,0,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n9109 : R M9109 G := by
  apply branch u v required M9109 false P30
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,-1,0,1,-1] (by decide +kernel) (by rfl)
def M9137 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n9137 : R M9137 G := by
  apply branch u v required M9137 false P25
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0,-1,0] (by decide +kernel) (by rfl)
def M9141 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,8),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,12)]
theorem n9141 : R M9141 G := by
  apply branch u v required M9141 false P117
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,-1,3,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,-2,-1,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-1,0,1] (by decide +kernel) (by rfl)
def M9143 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,0,2),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,6)]
theorem n9143 : R M9143 G := by
  apply branch u v required M9143 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,2,-3,-1] (by decide +kernel) (by rfl)
def M9152 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n9152 : R M9152 G := by
  apply branch u v required M9152 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,-1,1,-1] (by decide +kernel) (by rfl)
def M9155 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,8),(0,0,0,1,0,0,2,4),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,12)]
theorem n9155 : R M9155 G := by
  apply branch u v required M9155 false P117
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [7,7,0,-1,0,0,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [5,0,0,4,0,0,5,-2,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-3,0,3] (by decide +kernel) (by rfl)
def M9157 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,12)]
theorem n9157 : R M9157 G := by
  apply branch u v required M9157 false P43
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-1,2,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,1,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,3,-3,0] (by decide +kernel) (by rfl)
def M9173 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n9173 : R M9173 G := by
  apply branch u v required M9173 false P25
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,0,3,-3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0,-1,0] (by decide +kernel) (by rfl)
def M9179 : List V := [(1,0,0,0,0,0,2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,4),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,8)]
theorem n9179 : R M9179 G := by
  apply branch u v required M9179 false P31
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,-3,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [5,-4,-1,0,5,0,-5,2,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
def M9196 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n9196 : R M9196 G := by
  apply branch u v required M9196 false P25
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [3,0,0,0,2,-3,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,3,0,0,-4,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,0,3,-3,-1,0,3,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
#print axioms n8590
end Sun34.PaperC.Five
