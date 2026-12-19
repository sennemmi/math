import CGenF5Perms
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M3651 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n3651 : R M3651 G := by
  apply branch u v required M3651 false P30
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1,2] (by decide +kernel) (by rfl)
def M3655 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,4,0,8),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,12)]
theorem n3655 : R M3655 G := by
  apply branch u v required M3655 false P86
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,2,0,0,3,-1,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,-1,0,3,0,-1,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,3,-1,-3,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,0,2,-3,0,3,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
def M3666 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,2,-2),(0,0,0,0,0,0,6,-2)]
theorem n3666 : R M3666 G := by
  apply branch u v required M3666 false P55
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,-1,1] (by decide +kernel) (by rfl)
def M3688 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,2,0,0,6),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n3688 : R M3688 G := by
  apply branch u v required M3688 false P48
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-3,0,-3,-1,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [3,0,0,2,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,0,0,0,-4,2,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
def M3700 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,12),(0,0,0,0,2,0,0,10),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,16)]
theorem n3700 : R M3700 G := by
  apply branch u v required M3700 false P25
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,-3,0,0,-1,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-10,9,0,0,0,9,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,3,0,0,-4,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-3,0,3,-3,-1,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,-9,0,9,0,-9,9,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,9,-9,0,0,-9,6] (by decide +kernel) (by rfl)
def M3712 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,4),(0,0,0,0,0,0,0,8)]
theorem n3712 : R M3712 G := by
  apply branch u v required M3712 false P24
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,2,0,0,-3,3,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
def M3725 : List V := [(1,0,0,0,0,0,2,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,6),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,4,4),(0,0,0,0,0,0,0,8)]
theorem n3725 : R M3725 G := by
  apply branch u v required M3725 false P25
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-1,7,0,0,-7,7,4,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,0,-1,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-6,5,0,0,0,5,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,-3,-1,3,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,0,1,1,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,-4,0,3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,-5,5,0,0,3,-6] (by decide +kernel) (by rfl)
def M3740 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,0,4),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3740 : R M3740 G := by
  apply branch u v required M3740 false P30
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,-1,0,0,-1,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,0,2,-1,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,-2,1,-1,0,0] (by decide +kernel) (by rfl)
def M3744 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,0),(0,0,0,0,4,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-4)]
theorem n3744 : R M3744 G := by
  apply branch u v required M3744 false P26
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M3756 : List V := [(1,0,0,0,0,2,2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,2,2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n3756 : R M3756 G := by
  apply branch u v required M3756 false P30
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
def M3761 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-6),(0,0,0,0,0,4,0,-8),(0,0,0,0,0,0,2,-4)]
theorem n3761 : R M3761 G := by
  apply branch u v required M3761 false P27
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M3775 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n3775 : R M3775 G := by
  apply branch u v required M3775 false P31
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,0,0,1] (by decide +kernel) (by rfl)
def M3799 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n3799 : R M3799 G := by
  apply branch u v required M3799 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
def M3806 : List V := [(1,0,0,0,0,0,0,12),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,12),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,16),(0,0,0,0,0,0,0,24)]
theorem n3806 : R M3806 G := by
  apply branch u v required M3806 false P17
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,6,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,-6,0,0,0,0,6,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,3,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-7,0,0,6,6,0,-6,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,6,-6,-6,6,0,6] (by decide +kernel) (by rfl)
def M3818 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,-2,0)]
theorem n3818 : R M3818 G := by
  apply branch u v required M3818 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M3823 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,4,4),(0,0,0,0,0,0,0,8)]
theorem n3823 : R M3823 G := by
  apply branch u v required M3823 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,-2,2,0,0] (by decide +kernel) (by rfl)
def M3827 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,4,0),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,2)]
theorem n3827 : R M3827 G := by
  apply branch u v required M3827 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,3,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,2,-1,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,-1,2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,0,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,3,-1,1,0] (by decide +kernel) (by rfl)
def M3832 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,4,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,4)]
theorem n3832 : R M3832 G := by
  apply branch u v required M3832 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,3,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-4,0,-1,-4,0,4,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [8,0,-1,0,8,-8,0,-2,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-4,4,-1,-4,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-4,4,-1,0,-4,0,2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [4,0,-5,4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [4,0,-5,0,4,0,-2,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
def M3838 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,4,-2,0),(0,0,0,0,0,8,-4,0)]
theorem n3838 : R M3838 G := by
  apply branch u v required M3838 false P36
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M3858 : List V := [(1,0,0,0,0,0,0,20),(0,1,0,0,0,0,0,12),(0,0,1,0,0,0,0,16),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,16),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,24)]
theorem n3858 : R M3858 G := by
  apply branch u v required M3858 false P18
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [10,-1,0,0,10,0,0,10,-10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-10,9,-10,0,0,-10,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-50,49,0,-50,0,0,-50,0,30] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-3,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [50,-1,-50,0,50,-50,0,50,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,2,-2,0] (by decide +kernel) (by rfl)
def M3866 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,1,0,3),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n3866 : R M3866 G := by
  apply branch u v required M3866 true P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,24,0,0,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,0,36,0,0,18,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,0,-24,0,0,-6,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,-24,0,0,-6,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,6,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,-12,0,3,-6,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,0,-12,3,0,-3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,0,0,2,-2,0,1,0,0] (by decide +kernel) (by rfl)
def M3886 : List V := [(1,0,0,0,0,2,0,2),(0,1,0,0,0,4,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,6,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n3886 : R M3886 G := by
  apply branch u v required M3886 false P17
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,0,-1,4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,0,3,-4,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [10,-1,0,-10,10,10,-13,0,12] (by decide +kernel) (by rfl)
def M3893 : List V := [(1,0,0,0,0,2,-2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,2),(0,0,0,0,0,4,-4,2),(0,0,0,0,0,0,0,4)]
theorem n3893 : R M3893 G := by
  apply branch u v required M3893 false P30
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M3907 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,1,0,1,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n3907 : R M3907 G := by
  apply branch u v required M3907 true P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,23,0,0,0,0,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,16,0,0,0,4,0,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-16,0,-8,0,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,8,0,0,2,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,8,0,0,0,2,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,2,0,-2,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-8,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,-4,2,2,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,0,-4,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,8,-8,4,0,-4,6] (by decide +kernel) (by rfl)
def M3923 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,8,4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,10,4),(0,0,0,0,2,0,6,2),(0,0,0,0,0,2,8,2),(0,0,0,0,0,0,12,4)]
theorem n3923 : R M3923 G := by
  apply branch u v required M3923 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,2,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,2,0,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,2,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,2,0,0,-1] (by decide +kernel) (by rfl)
def M3927 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,4,2)]
theorem n3927 : R M3927 G := by
  apply branch u v required M3927 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
def M3960 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,18),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,24)]
theorem n3960 : R M3960 G := by
  apply branch u v required M3960 false P86
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,-2,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
def M3965 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,14),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,14),(0,0,0,0,0,0,0,24)]
theorem n3965 : R M3965 G := by
  apply branch u v required M3965 false P94
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,8,0,0,0,0,0,-9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,0,-3,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,-1,0,0,-9,-9,0,9,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,-9,9,0,0,-9,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,-9,9,9,0,0,0] (by decide +kernel) (by rfl)
def M3973 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-8),(0,0,0,0,2,0,0,2),(0,0,0,0,0,4,0,-12),(0,0,0,0,0,0,2,-2)]
theorem n3973 : R M3973 G := by
  apply branch u v required M3973 false P83
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M4000 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,4)]
theorem n4000 : R M4000 G := by
  apply branch u v required M4000 false P38
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,-5,0,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-1,-7,0,7,0,-7,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
def M4009 : List V := [(1,0,0,0,0,0,0,10),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,12)]
theorem n4009 : R M4009 G := by
  apply branch u v required M4009 false P46
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,5,0,-5,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-6,5,0,0,0,0,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,0,-5,0,-5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,-5,5,0,5,0,0] (by decide +kernel) (by rfl)
def M4014 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,12)]
theorem n4014 : R M4014 G := by
  apply branch u v required M4014 false P36
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
def M4027 : List V := [(1,0,0,0,0,0,2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,2,2),(0,0,0,0,0,0,6,2),(0,0,0,0,0,0,0,4)]
theorem n4027 : R M4027 G := by
  apply branch u v required M4027 false P39
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,-4,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,8,0,0,-8,8,3,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,-8,0,0,0,3,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,0,0,-1,-3] (by decide +kernel) (by rfl)
def M4040 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n4040 : R M4040 G := by
  apply branch u v required M4040 false P41
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,-1,0] (by decide +kernel) (by rfl)
def M4055 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,-2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,0)]
theorem n4055 : R M4055 G := by
  apply branch u v required M4055 false P34
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M4059 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,8,-4)]
theorem n4059 : R M4059 G := by
  apply branch u v required M4059 false P47
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,2,0] (by decide +kernel) (by rfl)
def M4067 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-4),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,2,-4,2)]
theorem n4067 : R M4067 G := by
  apply branch u v required M4067 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1,1] (by decide +kernel) (by rfl)
def M4086 : List V := [(1,0,0,0,0,0,8,-2),(0,1,0,0,0,0,10,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,10,-4),(0,0,0,0,0,0,12,-4)]
theorem n4086 : R M4086 G := by
  apply branch u v required M4086 false P42
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
def M4107 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,0,1),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4107 : R M4107 G := by
  apply branch u v required M4107 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-4,-1,0,2,-1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-5,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,0,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,3,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,4,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,0,0,2,2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,0,-1) [-1,0,2,-2,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-1,-2,-2,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,3,-2,0,0,-1,0] (by decide +kernel) (by rfl)
def M4121 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,2,0,1,0,3),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4121 : R M4121 G := by
  apply branch u v required M4121 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-4,-1,0,2,-1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-5,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-1,-2,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,3,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,4,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,0,2,2,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,0,-1) [-1,0,2,-2,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [1,0,-2,0,1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
def M4130 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,2),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,1,3),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n4130 : R M4130 G := by
  apply branch u v required M4130 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-4,-1,0,2,0,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-5,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-1,-2,0,-1,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,3,0,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,4,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,0,2,2,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,0,2,-2,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,0,-1) [-1,0,2,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,0,-2,1,0,1,-1,0] (by decide +kernel) (by rfl)
def M4150 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,0,1),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n4150 : R M4150 G := by
  apply branch u v required M4150 true P50
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,-3,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,6,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,3,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,0,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,4,0,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,0,6,0,0,-3,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,12,-6,3,0,0,-3] (by decide +kernel) (by rfl)
def M4163 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,1,7),(0,0,0,0,2,0,0,2),(0,0,0,0,0,1,1,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n4163 : R M4163 G := by
  apply branch u v required M4163 true P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,0,-6,3,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,3,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,0,36,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,4,-5,0,0,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,0,-1) [1,-2,0,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,2,0,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,-4,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
def M4171 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,2,1,0,0,3),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n4171 : R M4171 G := by
  apply branch u v required M4171 true P50
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,-3,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,-2,0,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-2,1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,3,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,6,-3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,4,0,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,0,2,-1,0,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,2,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M4176 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,1,3),(0,0,0,0,2,0,0,2),(0,0,0,0,0,1,1,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n4176 : R M4176 G := by
  apply branch u v required M4176 true P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,0,-6,3,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,-12,0,0,0,0,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-12,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,6,3,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,2,-2,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,2,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,0,2,1,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,0,-1) [-1,0,2,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,0,2,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-4,2,1,0,-2,2] (by decide +kernel) (by rfl)
def M4184 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,10),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,12)]
theorem n4184 : R M4184 G := by
  apply branch u v required M4184 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,-4,4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,4,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,4,-4,0,0,0,4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,0,0,0,4] (by decide +kernel) (by rfl)
def M4207 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n4207 : R M4207 G := by
  apply branch u v required M4207 false P24
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,3,-3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M4225 : List V := [(1,0,0,0,0,2,4,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,4,0),(0,0,0,0,0,0,6,2),(0,0,0,0,0,0,0,4)]
theorem n4225 : R M4225 G := by
  apply branch u v required M4225 false P39
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,-3,-1,0,0,3,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [3,0,2,0,0,-3,3,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-3,0,-1,3,-3,0,0,1,3] (by decide +kernel) (by rfl)
#print axioms n3651
end Sun34.PaperC.Five
