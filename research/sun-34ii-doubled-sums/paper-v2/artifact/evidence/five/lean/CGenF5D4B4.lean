import CGenF5Level3
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M4273 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n4273 : R M4273 G := by
  apply branch u v required M4273 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,-1,0,1,1,0],[1,-1,0,1,0,1],[2,-2,0,2,0,1]] (target:=M4270) (by rfl) n4270
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,1,0,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M4272) (by rfl) n4272
def M4285 : List V := [(1,0,0,0,0,2,4,-4),(0,1,0,0,0,2,8,-8),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,6,-6),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,4,-8)]
theorem n4285 : R M4285 G := by
  apply branch u v required M4285 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[1,0,1,0,0,1,-1],[1,0,1,0,0,0,0],[2,0,2,0,0,0,-1]] (target:=M4278) (by rfl) n4278
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,-1,0,-1,0]] (target:=M4284) (by rfl) n4284
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,-2,0] (by decide +kernel) (by rfl)
def M4307 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n4307 : R M4307 G := by
  apply branch u v required M4307 false P26
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[1,1,0,0,0,-1,1],[1,1,0,0,0,-1,0]] (target:=M4306) (by rfl) n4306
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,2,0,0,-1,-1],[0,0,0,1,0,0,0],[2,0,2,0,1,-2,-1],[2,0,2,0,0,-1,-1],[1,0,1,0,0,-1,0],[2,0,2,0,0,-2,-1]] (target:=M4300) (by rfl) n4300
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[0,0,0,1,0,0,0],[-2,2,-2,0,1,0,1],[-2,2,-2,0,0,1,1],[-1,1,-1,0,0,0,1],[-2,2,-2,0,0,0,1]] (target:=M4300) (by rfl) n4300
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
def M4327 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4327 : R M4327 G := by
  apply branch u v required M4327 false P7
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[1,0,0,0,1,-1,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,0,1,0,-1,1,0,0],[0,0,0,0,0,0,0,1]] (target:=M4213) (by rfl) n4213
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4357 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,2,2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,2,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4357 : R M4357 G := by
  apply branch u v required M4357 false P7
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,0,1,-1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,-1,0,1,-1,1],[0,0,0,0,0,0,1]] (target:=M4213) (by rfl) n4213
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4360 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,2,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n4360 : R M4360 G := by
  apply branch u v required M4360 false P22
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-2,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,0,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4359) (by rfl) n4359
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,2,-2,1,0,0] (by decide +kernel) (by rfl)
def M4373 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n4373 : R M4373 G := by
  apply branch u v required M4373 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,-4,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-1,7,0,0,-7,0,7,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,1,0,-2],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,-1,1,0,-2],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,0,1,0,-1,2,0,-2],[0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,1,-1,0,2]] (target:=M4372) (by rfl) n4372
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-1,0,0,21,-21,0,0,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-22,21,0,0,0,0,21,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-8,0,7,0,0,7,0,-7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,20,0,0,-21,0,0,0,-14] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,4,0,0,4,-4,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,2,0,-4] (by decide +kernel) (by rfl)
def M4384 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,2),(0,0,0,0,0,0,6,-2)]
theorem n4384 : R M4384 G := by
  apply branch u v required M4384 false P81
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,-1,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,0,-2,2,0,0,0],[3,0,1,-3,3,0,0,1],[1,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0],[1,0,0,-1,1,1,0,0],[-1,0,0,1,-1,0,1,-1],[2,0,0,-2,2,0,0,1],[3,0,0,-3,3,0,0,1]] (target:=M4383) (by rfl) n4383
def M4393 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,4,8,-12)]
theorem n4393 : R M4393 G := by
  apply branch u v required M4393 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,3,-2,-1,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,0,0,-2,0,1],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,0,0,1,0,0],[-2,2,0,0,-2,0,1]] (target:=M4392) (by rfl) n4392
  · exact castRows u v required _ [[2,1,-2,2,0,2,1],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[-1,0,1,-1,0,-1,0],[2,0,-2,2,0,2,1]] (target:=M4392) (by rfl) n4392
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,-1,1,-1,1],[-1,0,0,1,-1,1,0]] (target:=M4377) (by rfl) n4377
def M4400 : List V := [(1,0,0,0,0,0,0,-2),(0,1,0,0,0,0,0,-6),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,14),(0,0,0,0,0,0,2,-6)]
theorem n4400 : R M4400 G := by
  apply branch u v required M4400 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0,1,0],[1,-1,2,0,0,0,1,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[-1,1,-1,0,0,0,0,0],[1,-1,1,0,0,0,1,1],[1,-1,1,0,0,0,1,0]] (target:=M4398) (by rfl) n4398
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M4422 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,-2,2,-2),(0,0,0,0,0,0,4,-4)]
theorem n4422 : R M4422 G := by
  exact symmetry u v required M4422 M3765 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0,-1],[0,0,0,1,0,0],[0,0,1,0,0,0],[0,1,0,0,0,0],[0,0,0,0,1,-1],[0,0,0,0,0,-1]] (by rfl) n3765
def M4427 : List V := [(1,0,0,0,0,2,2,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,2,-6),(0,0,0,0,0,0,4,-4)]
theorem n4427 : R M4427 G := by
  apply branch u v required M4427 false P15
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,-3,0,-2,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,1,-1,1,-1],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M4426) (by rfl) n4426
def M4447 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,8,0),(0,0,0,0,0,0,0,2)]
theorem n4447 : R M4447 G := by
  exact symmetry u v required M4447 M558 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,-2,0,2,0],[-1,1,0,-3,0,2,0],[-1,0,1,-1,0,1,0],[0,0,0,-3,0,2,0],[0,0,0,-3,1,2,0],[0,0,0,-3,0,2,1],[0,0,0,-4,0,3,0]] (by rfl) n558
def M4485 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,2,0,-2)]
theorem n4485 : R M4485 G := by
  apply branch u v required M4485 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,-1],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,1,0,0,0,1]] (target:=M3780) (by rfl) n3780
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,1,0]] (target:=M4483) (by rfl) n4483
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-2,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M4495 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,4,-4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,4,0,-4)]
theorem n4495 : R M4495 G := by
  apply branch u v required M4495 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,0,0]] (target:=M4486) (by rfl) n4486
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,1,0,-1,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,1,0,0,0]] (target:=M4486) (by rfl) n4486
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,0]] (target:=M4494) (by rfl) n4494
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M4533 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n4533 : R M4533 G := by
  apply branch u v required M4533 false P12
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,1,0,0,0,-1,0,1],[0,0,0,1,0,0,0,0],[-1,1,-1,0,1,-1,0,1],[-2,2,-2,0,0,-1,1,2],[-1,1,-1,0,0,-1,1,1],[-2,2,-2,0,0,-2,1,3],[-2,2,-2,0,0,-2,1,2]] (target:=M4531) (by rfl) n4531
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,0,-4,0,2,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,-2,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,-2,2,0,-2,0] (by decide +kernel) (by rfl)
def M4534 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4534 : R M4534 G := by
  exact symmetry u v required M4534 M1052 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,0],[-1,1,0,0,-3,0,3,-1],[-1,0,0,1,-4,0,4,-1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,1,3,0],[0,0,0,0,-5,0,4,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n1052
def M4586 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,-2,4),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2),(0,0,0,0,4,-4,-4,4)]
theorem n4586 : R M4586 G := by
  apply branch u v required M4586 false P7
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,1,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M4570) (by rfl) n4570
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,2,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[2,0,-2,2,0,1],[1,0,-1,1,0,0]] (target:=M4577) (by rfl) n4577
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[1,0,0,0,1,-1],[0,0,0,1,0,0],[1,0,-1,0,2,-1],[1,0,-1,0,1,0],[2,0,-2,0,2,-1]] (target:=M4585) (by rfl) n4585
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M4601 : List V := [(1,0,0,0,0,0,6,-2),(0,1,0,0,0,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,2,-2),(0,0,0,0,0,0,10,-4)]
theorem n4601 : R M4601 G := by
  apply branch u v required M4601 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,2,-1,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1,0,-1],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[1,0,0,-1,2,1,0,-1],[1,0,0,-1,1,2,0,-1],[1,0,0,-1,1,1,1,-1],[2,0,0,-2,2,2,0,-1],[1,0,0,-1,1,1,0,-1]] (target:=M4600) (by rfl) n4600
def M4602 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,8),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,10)]
theorem n4602 : R M4602 G := by
  exact symmetry u v required M4602 M1163 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-3,0,3,2],[-1,1,0,0,-4,0,4,2],[-1,0,0,1,-2,0,2,1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,2,2],[0,0,0,0,-3,1,2,2],[0,0,0,0,-1,0,0,1],[0,0,0,0,-5,0,5,3]] (by rfl) n1163
def M4638 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,4,-2),(0,0,0,0,0,0,6,-2)]
theorem n4638 : R M4638 G := by
  apply branch u v required M4638 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,-1,2,0,0,0,-2,2],[0,0,1,0,0,0,0,0],[1,-1,1,1,0,0,-1,1],[2,-2,2,0,1,0,-2,2],[1,-1,1,0,0,1,-1,1],[2,-2,2,0,0,0,-1,2],[2,-2,2,0,0,0,-2,3],[3,-3,3,0,0,0,-3,4]] (target:=M4636) (by rfl) n4636
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M4649 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4649 : R M4649 G := by
  apply branch u v required M4649 false P55
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,2],[0,0,1,0,0,0,0],[-1,0,-1,1,0,0,1],[-1,0,-1,0,1,0,1],[2,0,2,0,0,1,-2],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M4644) (by rfl) n4644
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,0,-1,0,0]] (target:=M4648) (by rfl) n4648
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M4671 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n4671 : R M4671 G := by
  exact symmetry u v required M4671 M1367 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-3,0,2,0],[-1,0,0,1,-4,0,2,0],[-1,1,0,0,-2,0,1,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,1,0],[0,0,0,0,-3,0,1,1],[0,0,0,0,-5,1,1,0],[0,0,0,0,-5,0,2,0]] (by rfl) n1367
def M4694 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,4,0,0,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n4694 : R M4694 G := by
  exact symmetry u v required M4694 M4692 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,0,-1,3,0],[-1,0,0,1,1,-1,0],[-1,0,1,0,0,1,0],[-1,1,0,0,-1,2,0],[0,0,0,0,1,-3,0],[0,0,0,0,0,-1,0],[0,0,0,0,0,-1,1]] (by rfl) n4692
def M4702 : List V := [(1,0,0,0,0,0,12,-2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,-2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,12,-2),(0,0,0,0,0,0,14,-2)]
theorem n4702 : R M4702 G := by
  apply branch u v required M4702 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,-3,0,0,3,0,0],[-5,0,-4,0,0,5,0,1],[-4,0,-4,1,0,4,0,1],[-2,0,-2,0,1,2,0,0],[-4,0,-4,0,0,5,0,1],[-3,0,-3,0,0,3,1,0],[-3,0,-3,0,0,3,0,1],[-7,0,-7,0,0,7,0,2]] (target:=M4700) (by rfl) n4700
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,2,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,0,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,1] (by decide +kernel) (by rfl)
def M4710 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n4710 : R M4710 G := by
  exact symmetry u v required M4710 M1446 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0,0,3,-2],[0,0,0,1,0,0,2,-2],[0,1,0,0,0,0,4,-3],[0,0,1,0,0,0,1,-1],[0,0,0,0,1,0,2,-2],[0,0,0,0,0,0,2,-1],[0,0,0,0,0,1,4,-3],[0,0,0,0,0,0,5,-3]] (by rfl) n1446
def M4727 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,10,-4)]
theorem n4727 : R M4727 G := by
  apply branch u v required M4727 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-5,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,-2,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-1,0,0,4,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,0,-4,0,-4,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,0,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,0,-1,0,2,0,2,0],[0,0,0,1,0,0,0,0],[1,0,-1,0,2,0,1,0],[2,0,-2,0,2,1,2,0],[0,0,0,0,0,0,1,0],[2,0,-2,0,2,0,2,1],[1,0,-1,0,1,0,1,0]] (target:=M4726) (by rfl) n4726
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,2,-2,0] (by decide +kernel) (by rfl)
def M4746 : List V := [(1,0,0,0,0,0,0,12),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,16),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,8),(0,0,0,0,0,2,0,16),(0,0,0,0,0,0,2,4),(0,0,0,0,0,0,0,20)]
theorem n4746 : R M4746 G := by
  apply branch u v required M4746 false P7
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-7,0,0,0,0,-6,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [18,-1,0,18,0,0,0,0,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,0,0,-6,0,0,-6,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,5,-6,0,0,-6,6,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-18,17,0,-18,0,0,18,0,-12] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,1,-1,-1],[0,0,1,0,0,0,0,0,0],[-1,1,0,1,-1,0,1,-1,-1],[-1,1,0,0,0,0,1,-1,-1],[0,0,0,0,0,1,0,0,0],[-1,1,0,0,-1,0,2,-1,-1],[0,0,0,0,0,0,0,1,0],[1,-1,0,0,1,0,-1,1,1]] (target:=M4745) (by rfl) n4745
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-6,-1,6,-6,0,6,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [6,-1,-6,0,6,-6,0,6,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,0,3,0] (by decide +kernel) (by rfl)
def M4788 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,0,4,0)]
theorem n4788 : R M4788 G := by
  apply branch u v required M4788 false P78
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,1,0,-1],[0,0,0,1,0,0],[1,0,0,1,1,-1],[-1,0,0,-1,0,1],[0,0,0,0,0,1]] (target:=M4766) (by rfl) n4766
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,-1,1,1,0,-1],[0,0,0,1,0,0],[1,-1,0,1,1,0],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M4782) (by rfl) n4782
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[1,0,0,1,0,0],[0,0,0,1,0,0],[1,0,-1,1,1,0],[1,0,-1,1,0,0],[0,0,0,0,0,1]] (target:=M4785) (by rfl) n4785
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1],[-1,0,1,1,-1,-1],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M4787) (by rfl) n4787
def M4802 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4802 : R M4802 G := by
  apply branch u v required M4802 false P55
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,-2,0,0,0,2],[0,0,1,0,0,0,0],[-1,0,-1,1,0,0,1],[1,0,1,0,1,0,-1],[2,0,2,0,0,1,-2],[1,0,1,0,0,0,0],[1,0,1,0,0,0,-1]] (target:=M4799) (by rfl) n4799
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M4834 : List V := [(1,0,0,0,0,0,0,-6),(0,1,0,0,0,0,0,-8),(0,0,1,0,0,0,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,4)]
theorem n4834 : R M4834 G := by
  apply branch u v required M4834 false P7
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,1,0],[-1,1,1,-1,0,0,1,0],[-1,1,0,0,0,0,1,0],[-1,1,0,-1,1,0,1,0],[0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,0,0],[0,0,0,0,0,0,0,1],[-1,1,0,-1,0,0,1,0]] (target:=M4833) (by rfl) n4833
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,0,3,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-3,2,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,0,-2,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
def M4850 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,0,0,0,-2),(0,0,0,1,2,-2,0,0),(0,0,0,0,4,-2,0,0),(0,0,0,0,0,0,2,2)]
theorem n4850 : R M4850 G := by
  apply branch u v required M4850 false P69
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[1,1,1,0,0,-1,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,0],[0,0,0,0,0,0,1]] (target:=M4844) (by rfl) n4844
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,1] (by decide +kernel) (by rfl)
def M4856 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,6,-4,0),(0,0,0,0,0,0,0,2)]
theorem n4856 : R M4856 G := by
  apply branch u v required M4856 false P12
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1,0],[1,-1,2,0,0,1,-1,0],[0,0,0,1,0,0,0,0],[2,-2,2,0,1,2,-1,0],[2,-2,2,0,0,3,-1,0],[1,-1,1,0,0,1,0,0],[3,-3,3,0,0,3,-1,0],[0,0,0,0,0,0,0,1]] (target:=M4855) (by rfl) n4855
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,0,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
def M4876 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,0,0),(0,0,0,0,6,0,-2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,0,2)]
theorem n4876 : R M4876 G := by
  exact symmetry u v required M4876 M1334 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,0,0,1],[-1,0,0,1,-1,0,1],[-1,1,0,0,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,-1,0,1],[0,0,0,0,-1,0,2],[0,0,0,0,-1,1,0]] (by rfl) n1334
def M4901 : List V := [(1,0,0,0,0,8,2,0),(0,1,0,0,0,6,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,2,0),(0,0,0,0,2,4,0,0),(0,0,0,0,0,12,2,0),(0,0,0,0,0,0,0,2)]
theorem n4901 : R M4901 G := by
  apply branch u v required M4901 false P52
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,2,0,0,0,1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,2,1,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,2,0,-2,0,-1,2],[-3,0,4,0,-3,0,-1,3],[0,0,0,1,0,0,0,0],[-4,0,4,0,-3,0,-1,4],[-4,0,4,0,-4,1,-1,4],[-1,0,1,0,-1,0,0,1],[-6,0,6,0,-6,0,-1,6],[0,0,0,0,0,0,0,1]] (target:=M4855) (by rfl) n4855
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M4918 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4918 : R M4918 G := by
  exact symmetry u v required M4918 M1367 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-3,0,3,-1],[-1,1,0,0,-4,0,4,-2],[-1,0,0,1,-2,0,2,-1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-3,0,2,-1],[0,0,0,0,-3,1,2,-1],[0,0,0,0,-5,0,4,-2],[0,0,0,0,-5,0,5,-3]] (by rfl) n1367
def M4935 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,2,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n4935 : R M4935 G := by
  apply branch u v required M4935 false P8
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,-1,0],[-1,0,1,1,-1,1,-1,0],[0,0,0,1,0,0,0,0],[-2,0,0,2,-1,2,-1,0],[-1,0,0,1,-1,2,-1,0],[-1,0,0,1,-1,1,0,0],[-2,0,0,2,-2,2,-1,1],[-2,0,0,2,-2,2,-1,0]] (target:=M4934) (by rfl) n4934
def M4936 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,10)]
theorem n4936 : R M4936 G := by
  exact symmetry u v required M4936 M1316 P25 (move P25) (u (P25 0)) (v (P25 0)) (moved_u _) (moved_v _) pr25 [[-1,0,0,0,-2,0,2,0],[-1,1,0,0,-4,0,4,-1],[-1,0,0,1,-3,0,3,-1],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,1,3,0],[0,0,0,0,-5,0,4,0],[0,0,0,0,-5,0,5,-1]] (by rfl) n1316
def M4948 : List V := [(1,0,0,0,0,0,0,18),(0,1,0,0,0,0,0,6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,2),(0,0,0,0,0,2,0,6),(0,0,0,0,0,0,2,18),(0,0,0,0,0,0,0,20)]
theorem n4948 : R M4948 G := by
  apply branch u v required M4948 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,4,-1,0,0,-3,0,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,0,9,-9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,-1,0,-27,0,27,-27,0,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,0,-1,1,0,1,0],[1,0,0,0,1,-1,0,0,0]] (target:=M4947) (by rfl) n4947
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-27,26,-27,0,0,0,0,-27,9] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,1,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,-1,0,1,1,0,1,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[1,-1,0,1,0,0,1,1,0],[-1,1,0,-1,0,0,-1,0,0]] (target:=M4947) (by rfl) n4947
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [27,-28,0,0,27,0,0,0,9] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,-3,0,0,-3,3,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-7,0,6,0,0,-6,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,3,0,0] (by decide +kernel) (by rfl)
def M4981 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,6,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n4981 : R M4981 G := by
  apply branch u v required M4981 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-51,-1,0,-51,0,51,-51,21,-36] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,0,1,0,-1,1,0,0,-1],[0,0,0,1,0,0,0,0,0],[-1,0,0,0,0,1,0,0,-1],[-1,0,0,0,-1,2,0,0,-1],[0,0,0,0,0,0,1,0,0],[-1,0,0,0,-1,1,0,1,-1],[1,0,0,0,1,-1,0,0,1]] (target:=M3536) (by rfl) n3536
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,1,-1,0,1,0,0,0,0],[-1,1,-1,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,1,-1,0,0,0,0,1,0],[1,-1,1,0,0,0,0,0,0]] (target:=M3536) (by rfl) n3536
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,-2,1,0] (by decide +kernel) (by rfl)
def M4997 : List V := [(1,0,0,0,0,0,0,16),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,12),(0,0,0,1,0,0,0,18),(0,0,0,0,2,0,0,4),(0,0,0,0,0,2,0,12),(0,0,0,0,0,0,2,8),(0,0,0,0,0,0,0,20)]
theorem n4997 : R M4997 G := by
  apply branch u v required M4997 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-9,0,0,0,0,-8,0,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,8,0,0,0,0,8,-4] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,0,0,-1],[0,0,1,0,0,0,0,0,0],[1,0,0,2,0,0,0,0,-1],[1,0,0,1,1,0,0,0,-1],[0,0,0,0,0,1,0,0,0],[1,0,0,1,0,0,1,0,-1],[0,0,0,0,0,0,0,1,0],[-1,0,0,-1,0,0,0,0,1]] (target:=M4934) (by rfl) n4934
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,0,8,8,0,0,-8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,4,0,0,0,-4,4,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-9,0,8,0,0,-8,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-25,0,0,24,24,-24,0,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,8,-8,0,0,0,8,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0,1,0],[0,0,1,0,0,0,0,0,0],[-1,0,1,1,-1,-1,0,1,0],[-1,0,1,0,0,-1,0,1,0],[0,0,0,0,0,1,0,0,0],[-1,0,1,0,-1,-1,1,1,0],[0,0,0,0,0,0,0,1,0],[1,0,-1,0,1,1,0,-1,0]] (target:=M4934) (by rfl) n4934
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,-8,8,8,0,0,-4] (by decide +kernel) (by rfl)
def M5017 : List V := [(1,0,0,0,0,0,-2,2),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,0),(0,0,0,0,2,0,2,-2),(0,0,0,0,0,2,4,-4)]
theorem n5017 : R M5017 G := by
  apply branch u v required M5017 false P88
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,0,1,1,0]] (target:=M5014) (by rfl) n5014
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M5027 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-10),(0,0,0,0,0,0,2,2)]
theorem n5027 : R M5027 G := by
  apply branch u v required M5027 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,0,-3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0,0],[-1,0,1,0,0,0,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,0,0,0,1],[-1,0,1,0,-1,0,0,0]] (target:=M5026) (by rfl) n5026
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,0,0,-1] (by decide +kernel) (by rfl)
def M5042 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,8,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-2),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,10,-2)]
theorem n5042 : R M5042 G := by
  apply branch u v required M5042 false P42
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,-3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-3,0,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[-1,0,2,-1,0,0,-1,0],[0,0,0,1,0,0,0,0],[-1,0,1,-1,1,0,-1,0],[-1,0,1,-1,0,1,-1,0],[-2,0,2,-2,0,0,-1,0],[-1,0,1,-1,0,0,-1,1],[-1,0,1,-1,0,0,-1,0]] (target:=M3536) (by rfl) n3536
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,2,-2,0,2,-1] (by decide +kernel) (by rfl)
def M5053 : List V := [(1,0,0,0,0,0,4,0),(0,1,0,0,0,0,8,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,2)]
theorem n5053 : R M5053 G := by
  exact symmetry u v required M5053 M1316 P28 (move P28) (u (P28 0)) (v (P28 0)) (moved_u _) (moved_v _) pr28 [[-1,0,0,0,-2,0,2,0],[-1,0,0,1,-4,0,3,0],[-1,1,0,0,-3,0,2,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,-4,0,3,0],[0,0,0,0,-4,0,3,1],[0,0,0,0,-5,1,3,0],[0,0,0,0,-5,0,4,0]] (by rfl) n1316
def M5068 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,0,-4),(0,0,0,0,0,0,4,-4)]
theorem n5068 : R M5068 G := by
  exact symmetry u v required M5068 M3019 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (by rfl) n3019
def M5085 : List V := [(1,0,0,0,0,0,0,8),(0,1,0,0,0,2,0,4),(0,0,1,0,0,0,0,4),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,2),(0,0,0,0,0,4,0,4),(0,0,0,0,0,0,2,6),(0,0,0,0,0,0,0,10)]
theorem n5085 : R M5085 G := by
  apply branch u v required M5085 false P8
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[1,1,1,0,0,0,0,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,-1,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]] (target:=M1537) (by rfl) n1537
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-1,16,0,0,0,-8,16,-12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,0,8,0,8,0,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,0,0,-8,0,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,3,-4,0,0,0,4,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-9,0,8,0,8,-4,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,7,0,0,-8,0,4,0,-4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [16,-1,-16,16,0,16,8,-16,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,-1,-8,0,8,0,4,-8,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,4,-4,4,0,0,0] (by decide +kernel) (by rfl)
def M5104 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,18),(0,0,0,1,0,0,0,14),(0,0,0,0,2,0,0,14),(0,0,0,0,0,2,0,10),(0,0,0,0,0,0,2,2),(0,0,0,0,0,0,0,20)]
theorem n5104 : R M5104 G := by
  apply branch u v required M5104 false P26
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,0,1,1,0,-1,0,1,0],[1,0,1,0,1,-1,0,1,0],[1,0,1,0,0,0,0,1,0],[1,0,1,0,0,-1,1,1,0],[0,0,0,0,0,0,0,1,0],[-1,0,-1,0,0,1,0,-1,0]] (target:=M5026) (by rfl) n5026
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,0,9,0,-9,9,0,-6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-9,8,0,0,-9,0,0,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
#print axioms n4273
end Sun34.PaperC.Five
