import CGenF5Perms
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M1816 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,12),(0,0,0,0,2,0,0,-8),(0,0,0,0,0,2,0,-8),(0,0,0,0,0,0,2,-14)]
theorem n1816 : R M1816 G := by
  apply branch u v required M1816 false P116
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-4,0,0,-4,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,0,1,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-2,2,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,0,4,0] (by decide +kernel) (by rfl)
def M1853 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,4),(0,0,0,0,0,1,0,2),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n1853 : R M1853 G := by
  apply branch u v required M1853 true P23
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,-24,0,0,0,0,-6,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-6,0,0,-3,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,36,0,0,18,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,0,0,-12,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,0,6,-3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,0,24,6,0,-6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,24,-24,-6,12,0,-9] (by decide +kernel) (by rfl)
def M1922 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,1,0,0,7),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n1922 : R M1922 G := by
  apply branch u v required M1922 true P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-12,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,0,0,-36,-18,0,0,42] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,2,-2,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-25,0,24,0,0,0,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-7,0,0,6,3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,24,0,0,-6,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,0,-24,-12,6,0,21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,12,-12,-6,0,3,9] (by decide +kernel) (by rfl)
def M1941 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,1),(0,0,0,1,0,0,0,3),(0,0,0,0,1,0,0,3),(0,0,0,0,0,2,0,1),(0,0,0,0,0,0,2,3),(0,0,0,0,0,0,0,5)]
theorem n1941 : R M1941 G := by
  apply branch u v required M1941 true P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-17,0,0,0,0,0,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,-4,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,-1,0,-32,0,0,0,-8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-8,-4,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,2,-2,0,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-33,0,32,0,0,0,8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,15,0,0,-16,-8,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-1,-32,32,0,0,-8,8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,16,0,-16,-8,4,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-16,16,8,0,-4,-8] (by decide +kernel) (by rfl)
def M1944 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,1,0,1,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n1944 : R M1944 G := by
  apply branch u v required M1944 true P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-17,0,0,0,0,0,-4,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,-4,0,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-8,-4,0,2,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,2,-2,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,0,0,4,2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,16,0,-16,-8,4,4,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-16,16,8,0,-4,-2] (by decide +kernel) (by rfl)
def M1975 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,2),(0,0,0,0,0,4,-2,2),(0,0,0,0,0,0,0,4)]
theorem n1975 : R M1975 G := by
  apply branch u v required M1975 false P40
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,0,2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M1978 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,2),(0,0,0,0,0,4,-2,2),(0,0,0,0,0,0,0,4)]
theorem n1978 : R M1978 G := by
  apply branch u v required M1978 false P82
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M2008 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,-6)]
theorem n2008 : R M2008 G := by
  apply branch u v required M2008 false P100
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,3,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
def M2038 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-10)]
theorem n2038 : R M2038 G := by
  apply branch u v required M2038 false P83
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,2,0,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,2,0] (by decide +kernel) (by rfl)
def M2062 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-2,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,2),(0,0,0,0,0,4,-2,2),(0,0,0,0,0,0,0,4)]
theorem n2062 : R M2062 G := by
  apply branch u v required M2062 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,-2,-1,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M2064 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,2),(0,0,0,0,0,4,-2,2),(0,0,0,0,0,0,0,4)]
theorem n2064 : R M2064 G := by
  apply branch u v required M2064 false P79
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M2095 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,6,2,-6),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,4,-4)]
theorem n2095 : R M2095 G := by
  apply branch u v required M2095 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
def M2108 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,6,-6)]
theorem n2108 : R M2108 G := by
  apply branch u v required M2108 false P22
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,2,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,1,-1,-7,0,-7,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,0,0,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-7,8,-8,0,0,0,-4,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,0,2,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [7,-6,-1,0,7,0,3,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,-1,1] (by decide +kernel) (by rfl)
def M2113 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,10,-8),(0,0,1,0,0,0,8,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,12,-12)]
theorem n2113 : R M2113 G := by
  apply branch u v required M2113 false P22
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,0,-2,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M2117 : List V := [(1,0,0,0,0,0,2,-4),(0,1,0,0,0,0,2,-8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,-8),(0,0,0,0,0,2,2,-8),(0,0,0,0,0,0,4,-12)]
theorem n2117 : R M2117 G := by
  apply branch u v required M2117 false P41
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M2141 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,2,-8),(0,0,1,0,0,0,2,-4),(0,0,0,1,0,0,2,-10),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,4,-10)]
theorem n2141 : R M2141 G := by
  apply branch u v required M2141 false P105
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,-2,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,0,-1] (by decide +kernel) (by rfl)
def M2164 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,10,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,0),(0,0,0,0,0,2,-4,0),(0,0,0,0,0,0,0,2)]
theorem n2164 : R M2164 G := by
  apply branch u v required M2164 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M2171 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,4,-4)]
theorem n2171 : R M2171 G := by
  apply branch u v required M2171 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M2209 : List V := [(1,0,0,0,0,0,0,10),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,12)]
theorem n2209 : R M2209 G := by
  apply branch u v required M2209 false P28
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,0,5,-5,0,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,-5,0,0,-5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,-5,5,0,0,5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,-1,5,0,-5,0,0,-5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,2,-2,0] (by decide +kernel) (by rfl)
def M2216 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,12)]
theorem n2216 : R M2216 G := by
  apply branch u v required M2216 false P44
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-3,0,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,-1,0,2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,0,-3,0] (by decide +kernel) (by rfl)
def M2226 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,1,1,4),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n2226 : R M2226 G := by
  apply branch u v required M2226 true P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,-8,4,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-8,-2,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,15,0,-16,0,0,0,4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,0,0,2,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,4,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,16,0,-16,-4,8,-4,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-16,16,4,0,0,-6] (by decide +kernel) (by rfl)
def M2237 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-6),(0,0,0,1,0,0,0,-4),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-4),(0,0,0,0,0,0,2,-10)]
theorem n2237 : R M2237 G := by
  apply branch u v required M2237 false P81
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,-2,0,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M2251 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,6,-6)]
theorem n2251 : R M2251 G := by
  apply branch u v required M2251 false P19
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-5,1,-6,0,0,-5,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-2,1,0,0,-3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,-1,2,0,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-5,6,-1,-5,0,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [5,-4,-1,0,5,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [2,1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
def M2255 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,12,-12)]
theorem n2255 : R M2255 G := by
  apply branch u v required M2255 false P19
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
def M2260 : List V := [(1,0,0,0,0,0,2,-4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,-8),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,2,-8),(0,0,0,0,0,2,2,-8),(0,0,0,0,0,0,4,-12)]
theorem n2260 : R M2260 G := by
  apply branch u v required M2260 false P39
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M2272 : List V := [(1,0,0,0,0,0,0,22),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,26),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,22),(0,0,0,0,0,0,0,28)]
theorem n2272 : R M2272 G := by
  apply branch u v required M2272 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,-7,-1,0,0,8,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-55,-1,-55,0,0,55,0,-55,44] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,-1,0,-11,0,11,-11,0,11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-1,0,0,33,-33,0,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [55,-56,55,0,0,0,0,55,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-34,0,33,0,0,33,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-55,54,0,0,-55,0,0,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,-4,0,0,-4,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,7,0,-8,0,0,8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [8,1,-1,-8,8,0,-8,0,4] (by decide +kernel) (by rfl)
def M2275 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,10),(0,0,0,1,0,0,0,12),(0,0,0,0,2,0,0,10),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,14)]
theorem n2275 : R M2275 G := by
  apply branch u v required M2275 false P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,6,0,0,-6,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,4,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,0,0,-6,0,-6,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-6,6,0,0,0,6,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,0,-4,4,2] (by decide +kernel) (by rfl)
def M2282 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,2),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,4)]
theorem n2282 : R M2282 G := by
  apply branch u v required M2282 false P24
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
def M2285 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,2,0,4),(0,0,0,0,2,2,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,12)]
theorem n2285 : R M2285 G := by
  apply branch u v required M2285 false P90
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,2,3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,3,-1,-3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [3,0,0,-1,3,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-3,3,-3,-1,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-3,0,3,-4,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,0,3,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,-1,4,-4,4,-2,0,0] (by decide +kernel) (by rfl)
def M2330 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,10,-6),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,10,-6),(0,0,0,0,0,2,10,-6),(0,0,0,0,0,0,16,-8)]
theorem n2330 : R M2330 G := by
  apply branch u v required M2330 false P47
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,-2,0,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,0,-3,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,0,1,-1] (by decide +kernel) (by rfl)
def M2335 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,4,-4),(0,0,0,0,0,4,4,-4),(0,0,0,0,0,0,8,-4)]
theorem n2335 : R M2335 G := by
  apply branch u v required M2335 false P78
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,0] (by decide +kernel) (by rfl)
def M2359 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,0,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,2,-2),(0,0,0,0,0,4,2,-2),(0,0,0,0,0,0,4,0)]
theorem n2359 : R M2359 G := by
  apply branch u v required M2359 false P78
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M2364 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,2,-2),(0,0,0,0,0,4,2,-2),(0,0,0,0,0,0,4,0)]
theorem n2364 : R M2364 G := by
  apply branch u v required M2364 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,-2,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-1,-2,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,2,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M2381 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n2381 : R M2381 G := by
  apply branch u v required M2381 false P102
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M2403 : List V := [(1,0,0,0,0,0,0,10),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,12)]
theorem n2403 : R M2403 G := by
  apply branch u v required M2403 false P27
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,-2,0,-1,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,-1,-5,0,0,5,0,-5,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-6,5,0,0,0,0,5,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,0,-3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,0,-5,0,-5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,0,-5,5,0,5,0,0] (by decide +kernel) (by rfl)
def M2505 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,2,2,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n2505 : R M2505 G := by
  apply branch u v required M2505 false P16
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,1,1,0] (by decide +kernel) (by rfl)
def M2512 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,1,0,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,10)]
theorem n2512 : R M2512 G := by
  apply branch u v required M2512 true P14
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,31,0,0,0,0,0,8,-28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,0,2,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-16,0,-8,0,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,0,16,0,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,31,-32,0,0,0,-8,8,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-17,0,16,0,8,0,-4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-33,0,0,32,0,0,-8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,16,-16,0,-8,4,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,0,-4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,0,-48,48,-24,0,0,8] (by decide +kernel) (by rfl)
def M2534 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,1,0,0,2),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,1,4),(0,0,0,0,0,0,0,10)]
theorem n2534 : R M2534 G := by
  apply branch u v required M2534 true P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,6,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,6,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,0,6,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [1,-2,2,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,0,6,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,0,-24,0,-6,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,-6,0,6,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,0,-24,12,-6,0,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-12,12,0,3,-6,-3] (by decide +kernel) (by rfl)
def M2537 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,4),(0,0,0,0,0,1,0,7),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n2537 : R M2537 G := by
  apply branch u v required M2537 true P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,0,0,3,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,6,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,0,36,0,0,0,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,0,24,6,0,0,-21] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,1,-1) [-1,2,-2,0,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,0,-3,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,23,0,0,-24,-6,0,6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,0,-6,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,24,0,-24,-6,12,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-12,12,3,0,0,-6] (by decide +kernel) (by rfl)
def M2610 : List V := [(1,0,0,0,0,0,0,22),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,26),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,22),(0,0,0,0,0,0,0,28)]
theorem n2610 : R M2610 G := by
  apply branch u v required M2610 false P27
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,-7,-1,0,0,8,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-55,-1,-55,0,0,55,0,-55,44] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-1,0,33,0,-33,0,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,-1,0,0,-11,11,-11,0,11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [55,-56,55,0,0,0,0,55,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-55,54,0,-55,0,0,0,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-34,0,0,33,0,33,0,-11] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,7,-8,0,0,0,8,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,-4,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-8,1,-1,8,-8,0,-8,0,4] (by decide +kernel) (by rfl)
def M2613 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,12),(0,0,0,1,0,0,0,10),(0,0,0,0,2,0,0,10),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,14)]
theorem n2613 : R M2613 G := by
  apply branch u v required M2613 false P28
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,3,0,0,0,-4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,6,0,0,-6,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-4,4,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,0,-6,0,0,-6,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-6,0,6,0,0,6,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,-4,4,0,-4,4,2] (by decide +kernel) (by rfl)
def M2650 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,8,-4),(0,0,1,0,0,0,10,-6),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,10,-6),(0,0,0,0,0,2,10,-6),(0,0,0,0,0,0,16,-8)]
theorem n2650 : R M2650 G := by
  apply branch u v required M2650 false P45
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M2654 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,4,-4),(0,0,0,0,0,4,4,-4),(0,0,0,0,0,0,8,-4)]
theorem n2654 : R M2654 G := by
  apply branch u v required M2654 false P80
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,0,-1,0,-2,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,0,-1,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M2682 : List V := [(1,0,0,0,0,0,0,10),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,12)]
theorem n2682 : R M2682 G := by
  apply branch u v required M2682 false P27
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,-1,0,-5,0,5,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-3,0,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-6,0,5,0,0,0,0,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-5,4,0,0,-5,0,-5,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [5,-1,-5,0,5,0,5,-5,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,-2,0,2] (by decide +kernel) (by rfl)
def M2772 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,0),(0,0,1,0,0,6,0,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,2)]
theorem n2772 : R M2772 G := by
  apply branch u v required M2772 false P13
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,1,0,-1] (by decide +kernel) (by rfl)
def M2837 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,8)]
theorem n2837 : R M2837 G := by
  apply branch u v required M2837 false P27
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,0,3,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
def M2849 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,2,2,0,2),(0,0,0,0,4,0,0,0),(0,0,0,0,0,4,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,4)]
theorem n2849 : R M2849 G := by
  apply branch u v required M2849 false P33
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
def M2862 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,8,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n2862 : R M2862 G := by
  apply branch u v required M2862 false P41
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
#print axioms n1816
end Sun34.PaperC.Five
