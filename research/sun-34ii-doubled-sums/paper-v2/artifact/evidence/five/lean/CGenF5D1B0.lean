import CGenF5Perms
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M27 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,1,0,4),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n27 : R M27 G := by
  apply branch u v required M27 true P2
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,2,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,2,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,2,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,2,0,-2,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,-2,4,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,0,-4,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-4,4,0,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,0,-8,0,0,2,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-4,4,0,-2,0,2] (by decide +kernel) (by rfl)
def M86 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,2)]
theorem n86 : R M86 G := by
  apply branch u v required M86 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
def M98 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,2,0,0,1,0),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n98 : R M98 G := by
  apply branch u v required M98 true P28
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,4,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,-2,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-2,0,-1,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-5,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,36,0,-18,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,12,-6,0,3,0,-6] (by decide +kernel) (by rfl)
def M109 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,2,0,1,1,2),(0,0,0,0,1,1,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n109 : R M109 G := by
  apply branch u v required M109 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,6,-3,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,0,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-2,2,-1,0,-1,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,-2,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-4,0,-1,2,-2,0,-1,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,2,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-4,-1,2,0,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-5,2,0,-1,-2,3] (by decide +kernel) (by rfl)
def M122 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,2,0,1,1,6),(0,0,0,0,1,1,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n122 : R M122 G := by
  apply branch u v required M122 true P0
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,6,-3,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,0,3,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-2,2,-1,0,-1,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,-2,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-4,0,-1,2,-2,0,-1,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,2,-2,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-4,-1,2,0,-2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-5,2,0,-1,-2,2] (by decide +kernel) (by rfl)
def M131 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,2,0,0,1,7),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n131 : R M131 G := by
  apply branch u v required M131 true P28
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,4,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,-2,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,12,0,0,3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,0,18,0,0,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-5,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,3,-2,0,1,0,0] (by decide +kernel) (by rfl)
def M141 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,1,0,0,3),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n141 : R M141 G := by
  apply branch u v required M141 true P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,0,2,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,8,0,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,24,0,12,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,0,-8,0,0,-2,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,2,-2,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,4,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-17,0,0,16,0,-4,4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-8,8,0,4,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,0,0,4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,16,-16,8,0,-4,10] (by decide +kernel) (by rfl)
def M158 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,2,0,0,0,1,0),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n158 : R M158 G := by
  apply branch u v required M158 true P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,4,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-2,0,1,-1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,-1,36,-18,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,4,0,-5,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-6,12,0,3,0,-6] (by decide +kernel) (by rfl)
def M169 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,2,0,0,1,1,2),(0,0,0,1,0,0,0,4),(0,0,0,0,1,1,0,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n169 : R M169 G := by
  apply branch u v required M169 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,6,-3,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,0,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-2,2,0,-1,-1,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-4,0,2,-1,-2,0,-1,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,0,-2,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,2,-1,0,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,2,0,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,-2,3,0,1,2,-2] (by decide +kernel) (by rfl)
def M188 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,2,0,0,1,1,6),(0,0,0,1,0,0,0,4),(0,0,0,0,1,0,1,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n188 : R M188 G := by
  apply branch u v required M188 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,6,0,-3,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,0,3,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,3,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-2,2,0,-1,-1,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-4,0,2,-1,-2,-1,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,0,-2,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,2,-1,0,-1,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,2,0,-2,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,-2,3,0,2,1,-1] (by decide +kernel) (by rfl)
def M201 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,2,0,0,0,1,7),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n201 : R M201 G := by
  apply branch u v required M201 true P29
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,4,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,0,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-2,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,-12,0,0,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,18,0,0,0,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,0,0,12,0,3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-2,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,4,0,-5,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,0,2,-5,0,-1,0,1] (by decide +kernel) (by rfl)
def M209 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,2),(0,0,0,0,1,0,0,3),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n209 : R M209 G := by
  apply branch u v required M209 true P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,7,0,0,0,0,2,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,8,0,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-8,0,-4,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-16,0,0,-4,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,2,-2,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-17,0,16,0,8,-4,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,0,-2,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,-8,0,8,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-16,16,-8,0,4,10] (by decide +kernel) (by rfl)
def M239 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,2,0,0,0,1),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n239 : R M239 G := by
  apply branch u v required M239 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,0,-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-5,0,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,0,2,-1,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-5,0,0,1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,0,2,0,-1,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,4,-2,0,0,-2,-1] (by decide +kernel) (by rfl)
def M250 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,2,1,0,2,1),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n250 : R M250 G := by
  apply branch u v required M250 true P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,0,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-5,0,0,1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-1,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-4,3,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-1,-2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-3,1,0,0,1,1] (by decide +kernel) (by rfl)
def M260 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,2,0,1,2,1),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n260 : R M260 G := by
  apply branch u v required M260 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-5,0,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-1,-2,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,-4,3,0,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-1,-2,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-3,1,0,0,1,1] (by decide +kernel) (by rfl)
def M266 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,2,0,0,3,1),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n266 : R M266 G := by
  apply branch u v required M266 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-4,0,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-5,0,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,4,0,-1,-2,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-5,0,0,1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,4,-1,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-3,1,0,0,1,1] (by decide +kernel) (by rfl)
def M287 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,1),(0,0,1,0,0,0,2,1),(0,0,0,2,0,0,1,0),(0,0,0,0,2,0,2,1),(0,0,0,0,0,1,3,0),(0,0,0,0,0,0,4,1),(0,0,0,0,0,0,0,2)]
theorem n287 : R M287 G := by
  apply branch u v required M287 true P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,14,-24,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,-4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,22,-38,30] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,2,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,0,18,9,-18,23,-16] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,0,-2,0,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-14,-1,0,28,-14,-7,0,-3,-9] (by decide +kernel) (by rfl)
def M304 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,2,0,1,7,0),(0,0,0,0,1,1,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n304 : R M304 G := by
  apply branch u v required M304 true P5
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,-2,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,-8,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,0,-2,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,0,0,-2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-2,1,0,0,1,0] (by decide +kernel) (by rfl)
def M310 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,1),(0,0,1,0,0,0,2,1),(0,0,0,2,0,0,1,1),(0,0,0,0,2,0,2,1),(0,0,0,0,0,1,3,0),(0,0,0,0,0,0,4,1),(0,0,0,0,0,0,0,2)]
theorem n310 : R M310 G := by
  apply branch u v required M310 true P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,14,-24,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,-4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,22,-38,30] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,2,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [26,-53,0,0,26,13,-26,33,-36] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-4,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,0,1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,12,-6,-3,0,-1,-1] (by decide +kernel) (by rfl)
def M321 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,6,0),(0,0,0,2,0,1,3,0),(0,0,0,0,1,1,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n321 : R M321 G := by
  apply branch u v required M321 true P11
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,12,0,0,0,-8,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,-2,0,2,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,0,1,2,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,12,0,0,0,-2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-2,-2,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-2,1,1,-1,2,0] (by decide +kernel) (by rfl)
def M330 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n330 : R M330 G := by
  apply branch u v required M330 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M337 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,6,-2),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n337 : R M337 G := by
  apply branch u v required M337 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M344 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,1,0),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n344 : R M344 G := by
  apply branch u v required M344 true P31
  apply ten
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,-2,0,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,0,-2,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,0,-2,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-2,0,1,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-12,-1,0,24,-12,0,0,0,-4] (by decide +kernel) (by rfl)
def M349 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,2,0,0,1,7),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n349 : R M349 G := by
  apply branch u v required M349 true P31
  apply ten
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,-2,0,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,8,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,0,-2,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,4,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,-8,0,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,0,12,0,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
def M358 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,2,0,1,1,4),(0,0,0,0,1,1,0,0),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n358 : R M358 G := by
  apply branch u v required M358 true P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,-2,1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,-4,2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-4,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,2,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,2,-1,0,0,1,0] (by decide +kernel) (by rfl)
def M365 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,2,0,1,1,0),(0,0,0,0,1,1,0,0),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n365 : R M365 G := by
  apply branch u v required M365 true P21
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,2,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,0,-2,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-8,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-4,-4,4,2,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,-2,2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,0,1,2,-2,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,2,-1,-1,1,1,-1] (by decide +kernel) (by rfl)
def M375 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,1,6),(0,0,0,0,0,0,0,10)]
theorem n375 : R M375 G := by
  apply branch u v required M375 true P2
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,-33,0,0,0,-8,0,0,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,0,-8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,0,16,0,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,31,-32,0,0,8,0,-16,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-33,0,32,0,-8,8,0,20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,15,0,0,-16,4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,16,0,0,4,-8,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,-48,0,48,0,0,-24,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-16,16,0,-4,0,-4] (by decide +kernel) (by rfl)
def M393 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,1,1),(0,0,0,1,0,0,3,1),(0,0,0,0,2,0,3,1),(0,0,0,0,0,1,4,0),(0,0,0,0,0,0,5,1),(0,0,0,0,0,0,0,2)]
theorem n393 : R M393 G := by
  apply branch u v required M393 true P14
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,0,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-8,0,0,0,-4,10,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,-16,0,-4,0,6,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,-22,40,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,2,0,0,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,16,0,4,-8,14,-17] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,-36,0,36,0,-18,22,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,0,-2,2,0,0,-1,1] (by decide +kernel) (by rfl)
def M417 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,2,0,0,0,1,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n417 : R M417 G := by
  apply branch u v required M417 true P2
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-4,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,0,2,0,-1,1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,4,0,0,-5,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-2,0,0,-1,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,0,3,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,4,0,-1,-1,-1] (by decide +kernel) (by rfl)
def M428 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,2,0,1,0,3,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n428 : R M428 G := by
  apply branch u v required M428 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-4,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-4,0,2,-1,-2,0,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,0,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,2,-1,-1,-1,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,-2,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,0,2,-5,-1,0,1,3] (by decide +kernel) (by rfl)
def M435 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,2,0,0,1,3,0),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n435 : R M435 G := by
  apply branch u v required M435 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-4,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-4,0,2,-1,-1,-1,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,0,2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,2,-1,0,-2,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,-2,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,0,2,-5,0,-1,1,3] (by decide +kernel) (by rfl)
def M443 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,2),(0,0,2,0,0,0,1,3),(0,0,0,1,0,0,2,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,4,0),(0,0,0,0,0,0,0,4)]
theorem n443 : R M443 G := by
  apply branch u v required M443 true P2
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,3,0,0,0,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,-2,0,0,-1,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,0,-4,0,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,-4,0,2,-1,-1,1,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,4,0,0,-5,1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-2,0,4,-2,-1,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [2,0,-4,0,3,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,0,-1,2,0,0,-1,0] (by decide +kernel) (by rfl)
def M464 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,1),(0,0,2,0,0,0,1,1),(0,0,0,1,0,0,2,1),(0,0,0,0,2,0,2,1),(0,0,0,0,0,1,3,0),(0,0,0,0,0,0,4,1),(0,0,0,0,0,0,0,2)]
theorem n464 : R M464 G := by
  apply branch u v required M464 true P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,14,-24,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,0,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,-4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,22,-38,30] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [26,-53,0,26,0,13,-26,33,-36] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,0,2,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-4,1,0,1,0] (by decide +kernel) (by rfl)
def M481 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,2,0,0,1,7,0),(0,0,0,1,0,0,6,0),(0,0,0,0,1,0,3,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n481 : R M481 G := by
  apply branch u v required M481 true P5
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-4,0,-1,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,0,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,-2,0,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-2,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,-1,2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-2,0,-1,2,0] (by decide +kernel) (by rfl)
def M490 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,0,1),(0,0,2,0,0,0,1,0),(0,0,0,1,0,0,2,1),(0,0,0,0,2,0,2,1),(0,0,0,0,0,1,3,0),(0,0,0,0,0,0,4,1),(0,0,0,0,0,0,0,2)]
theorem n490 : R M490 G := by
  apply branch u v required M490 true P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,14,-24,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-3,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,-4,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,22,-38,30] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,18,0,9,-18,23,-16] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,0,2,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,0,-2,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,0,-4,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,-6,12,-3,0,-1,-4] (by decide +kernel) (by rfl)
def M505 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,2,0,0,1,3,0),(0,0,0,1,0,0,6,0),(0,0,0,0,1,1,2,0),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n505 : R M505 G := by
  apply branch u v required M505 true P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-5,0,0,0,0,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,0,0,-1) [-1,0,-2,0,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,-8,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-5,4,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,-2,0,1,0,2,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,-2,0,0,2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,4,-2,0,-2,2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-12,0,12,0,0,-2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,2,-1,1,-1,0] (by decide +kernel) (by rfl)
def M514 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n514 : R M514 G := by
  apply branch u v required M514 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-3,3,-3,-1,0,0,3,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [3,-3,0,-1,3,0,-3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M521 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n521 : R M521 G := by
  apply branch u v required M521 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,2,-2,-1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,-2,0,-1,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M528 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,2,0,0,1,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n528 : R M528 G := by
  apply branch u v required M528 true P36
  apply ten
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,-2,0,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,8,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,0,-2,0,0,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-2,1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,0,-8,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,0,-12,24,0,0,0,-4] (by decide +kernel) (by rfl)
def M534 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,2,0,0,1,0,7),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n534 : R M534 G := by
  apply branch u v required M534 true P36
  apply ten
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,-2,0,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,4,0,-2,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,8,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,3,-4,0,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,4,0,0,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,0,0,-2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [12,-1,-24,12,0,0,0,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,8,0,-8,0,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,2,0,0,0,1] (by decide +kernel) (by rfl)
def M543 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,2,0,0,1,1,4),(0,0,0,1,0,0,0,2),(0,0,0,0,1,0,1,0),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n543 : R M543 G := by
  apply branch u v required M543 true P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-4,0,0,-2,0,1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,-4,0,2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-4,0,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-8,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,2,-1,0,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [1,0,-2,0,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
def M554 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,2,0,0,1,1,0),(0,0,0,1,0,0,0,2),(0,0,0,0,1,1,0,0),(0,0,0,0,0,2,0,4),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,8)]
theorem n554 : R M554 G := by
  apply branch u v required M554 true P20
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-9,0,0,0,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,4,0,0,0,1,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,2,-2,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,4,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,-8,0,0,0,-2,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,-4,0,-4,4,2,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,7,0,0,-8,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,-2,1,0,2,-2,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [1,0,-2,0,2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-2,1,-1,-1,2] (by decide +kernel) (by rfl)
def M562 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,1,6),(0,0,0,0,0,0,0,10)]
theorem n562 : R M562 G := by
  apply branch u v required M562 true P3
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,-33,0,0,0,-8,0,0,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,-16,0,0,0,0,-8,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,16,0,0,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,0,0,0,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-16,31,-32,0,0,8,0,-16,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,15,0,-16,0,4,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-33,0,0,32,-8,8,0,20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,-48,48,0,0,0,-24,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,0,4,-8,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,16,-16,0,-4,0,-4] (by decide +kernel) (by rfl)
def M573 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,3,1),(0,0,0,1,0,0,1,1),(0,0,0,0,2,0,3,1),(0,0,0,0,0,1,4,0),(0,0,0,0,0,0,5,1),(0,0,0,0,0,0,0,2)]
theorem n573 : R M573 G := by
  apply branch u v required M573 true P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [14,27,0,0,0,0,0,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,-8,0,0,0,-4,10,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,4,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-16,-4,0,6,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-22,43,-44,0,0,0,-22,40,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,8,0,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-9,0,0,8,2,0,0,-5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,-36,36,0,0,-18,22,-20] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-16,0,16,4,-8,14,-17] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [1,0,0,-2,2,1,0,0,-1] (by decide +kernel) (by rfl)
def M594 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,6,0),(0,0,0,0,0,0,0,2)]
theorem n594 : R M594 G := by
  apply branch u v required M594 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M602 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,2,0,0,1,0,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n602 : R M602 G := by
  apply branch u v required M602 true P26
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,4,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,1,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,0,0,-12,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,12,-6,0,0,0,3,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,0,-4,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,0,-18,36,0,0,0,-6] (by decide +kernel) (by rfl)
def M612 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,2,0,0,1,1,2),(0,0,0,1,0,0,0,2),(0,0,0,0,1,0,1,6),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n612 : R M612 G := by
  apply branch u v required M612 true P1
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,11,0,0,0,6,0,-3,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,12,0,0,0,3,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,-6,0,0,3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,0,0,12,0,0,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,0,1,-1,0) [-1,2,-2,0,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-4,-1,2,0,-2,-1,0,5] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-2,-1,0,2,-1,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-5,2,0,0,-2,-1,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,-1,0,0) [-1,0,2,0,-2,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,-2,4,0,1,2,-1] (by decide +kernel) (by rfl)
def M619 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,4),(0,0,2,0,0,1,0,7),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,2),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,8)]
theorem n619 : R M619 G := by
  apply branch u v required M619 true P26
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-13,0,0,0,3,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,0,1,0,-1,0) [-1,0,-2,0,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,4,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-13,12,0,0,0,0,3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-37,0,18,0,0,0,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,11,0,0,-12,0,0,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,3,0,-4,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,2,0,0,0,1] (by decide +kernel) (by rfl)
#print axioms n27
end Sun34.PaperC.Five
