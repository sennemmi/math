import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M6858 : List V := [(1,0,0,0,0,0,4,2),(0,1,0,0,0,0,6,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,6,0),(0,0,0,0,0,2,8,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n6858 : R M6858 G := by
  apply branch u v required M6858 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-19,-1,0,-19,0,19,0,-11,6] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,-1,1,-1],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[-1,1,-1,0,1,0,-1,1,-1],[0,0,0,0,0,1,0,0,0],[-1,1,-1,0,0,0,0,1,-1],[-1,1,-1,0,0,0,-1,2,-1],[1,-1,1,0,0,0,1,-1,1]] (target:=M6857) (by rfl) n6857
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-11,10,0,-11,0,0,0,-4,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [21,-22,0,0,21,0,0,-8,15] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,-2,3,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
def M6877 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,4,0,2,-4),(0,0,0,0,6,0,2,-8),(0,0,0,0,0,2,0,-2)]
theorem n6877 : R M6877 G := by
  apply branch u v required M6877 false P49
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,1],[-2,-2,1,0,0,0,2],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,-1],[1,1,0,0,0,0,-1],[0,0,0,0,0,0,1],[-3,-3,0,0,0,1,3]] (target:=M6872) (by rfl) n6872
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,1,-2,1,0] (by decide +kernel) (by rfl)
def M6903 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,4,0,0,0),(0,0,0,0,6,-2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6903 : R M6903 G := by
  apply branch u v required M6903 false P56
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,1,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[1,0,0,1,0,0,0],[0,0,0,0,0,0,1]] (target:=M6896) (by rfl) n6896
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[2,0,1,0,2,-2,0],[0,0,0,1,0,0,0],[2,0,0,0,3,-2,0],[2,0,0,0,2,-1,0],[3,0,0,0,3,-2,0],[0,0,0,0,0,0,1]] (target:=M6900) (by rfl) n6900
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,1,-2],[1,0,0,1,0,0,-1],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,-1],[1,0,-1,1,0,1,-1],[3,0,-3,3,0,2,-3],[0,0,0,0,0,0,1]] (target:=M6902) (by rfl) n6902
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,0] (by decide +kernel) (by rfl)
def M6921 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,2,0,-2,-2),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,-2,0)]
theorem n6921 : R M6921 G := by
  apply branch u v required M6921 false P30
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M6918) (by rfl) n6918
  · exact castRows u v required _ [[1,1,-1,0,1,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[-1,0,1,0,-1,1,0],[-2,0,2,0,-2,1,1],[-2,0,2,0,-2,1,0]] (target:=M6920) (by rfl) n6920
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M6932 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,-2,0,0,4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6932 : R M6932 G := by
  apply branch u v required M6932 false P48
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,0],[-2,-2,1,0,0,2,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,-1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6928) (by rfl) n6928
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M6947 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,6,0,-4,-2),(0,0,0,0,0,2,-2,0)]
theorem n6947 : R M6947 G := by
  apply branch u v required M6947 false P35
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[2,0,1,2,0,-2,0],[1,0,0,2,0,-1,0],[0,0,0,0,1,0,0],[2,0,0,2,0,-1,0],[3,0,0,3,0,-2,1],[3,0,0,3,0,-2,0]] (target:=M6941) (by rfl) n6941
  · exact castRows u v required _ [[2,1,0,0,2,-1,0],[1,0,1,0,1,-1,0],[-1,0,0,1,-1,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[3,0,0,0,3,-1,1],[3,0,0,0,3,-1,0]] (target:=M6944) (by rfl) n6944
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1],[2,-2,1,0,2,0,-2],[1,-1,0,1,1,0,-1],[0,0,0,0,1,0,0],[2,-2,0,0,2,1,-2],[3,-3,0,0,3,1,-2],[3,-3,0,0,3,1,-3]] (target:=M6941) (by rfl) n6941
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M6956 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,8,0,0,-6),(0,0,0,1,6,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n6956 : R M6956 G := by
  apply branch u v required M6956 false P32
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M6953) (by rfl) n6953
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M7002 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,-2,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,6,0,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n7002 : R M7002 G := by
  apply branch u v required M7002 false P40
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-4,1,4,0,-4,-3,-2],[-5,0,6,0,-5,-4,-3],[-1,0,1,1,-1,-1,-1],[-3,0,3,0,-2,-2,-2],[-2,0,2,0,-2,-1,-1],[-3,0,3,0,-3,-2,-1],[-6,0,6,0,-6,-4,-3]] (target:=M7001) (by rfl) n7001
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
def M7016 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,0),(0,0,1,0,2,0,-2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,6,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n7016 : R M7016 G := by
  apply branch u v required M7016 false P23
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,0,0],[1,-1,2,0,0,-1,0],[-1,1,-1,1,0,0,0],[-3,3,-3,0,1,1,0],[-2,2,-2,0,0,1,0],[0,0,0,0,0,0,1],[-3,3,-3,0,0,1,0]] (target:=M7011) (by rfl) n7011
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,-1,0],[-2,2,1,0,-2,-2,0],[-1,1,0,1,-1,-1,0],[-3,3,0,0,-2,-2,0],[-2,2,0,0,-2,-1,0],[0,0,0,0,0,0,1],[-3,3,0,0,-3,-2,0]] (target:=M7015) (by rfl) n7015
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,-1,1],[1,0,1,-1,1,0,-1],[-1,0,0,2,-1,-1,1],[-3,0,0,3,-2,-2,3],[-2,0,0,2,-2,-1,2],[0,0,0,0,0,0,1],[-3,0,0,3,-3,-2,3]] (target:=M7011) (by rfl) n7011
def M7021 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,2,0,-2,0),(0,0,0,1,0,0,-2,2),(0,0,0,0,4,0,-2,0),(0,0,0,0,0,2,0,0)]
theorem n7021 : R M7021 G := by
  apply branch u v required M7021 false P77
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,-1,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,-1,0],[-2,0,2,0,-1,-1,0],[-1,0,1,0,-1,0,0],[0,0,0,0,0,0,1],[-2,0,2,0,-2,-1,0]] (target:=M7020) (by rfl) n7020
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,1,-1] (by decide +kernel) (by rfl)
def M7032 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,1,2,0,-2,2),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-4,2)]
theorem n7032 : R M7032 G := by
  apply branch u v required M7032 false P72
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,1,0,0,1,-1,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,1],[2,2,0,0,0,-1,0]] (target:=M7028) (by rfl) n7028
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M7033 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,10,-10)]
theorem n7033 : R M7033 G := by
  exact symmetry u v required M7033 M5160 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,1,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,0,1],[0,0,0,0,0,1,0]] (by rfl) n5160
def M7072 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7072 : R M7072 G := by
  exact symmetry u v required M7072 M1246 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,1],[0,0,1,0,-2],[0,0,0,1,-2],[0,0,0,0,-1]] (by rfl) n1246
def M7154 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7154 : R M7154 G := by
  apply branch u v required M7154 false P25
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,-1,0,0,0,1,0]] (target:=M7148) (by rfl) n7148
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,0],[-1,1,1,0,-1,0,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,0,-1,1,0],[0,0,0,0,0,0,1],[1,-1,0,0,1,0,0]] (target:=M7153) (by rfl) n7153
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M7162 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7162 : R M7162 G := by
  apply branch u v required M7162 false P54
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,1],[0,0,0,1,0,0,0],[1,0,1,0,1,0,-1],[-1,0,-1,0,0,1,1],[0,0,0,0,0,0,1],[1,0,1,0,0,0,-1]] (target:=M7157) (by rfl) n7157
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,1,0,-1,0,0]] (target:=M7161) (by rfl) n7161
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M7174 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2)]
theorem n7174 : R M7174 G := by
  apply branch u v required M7174 false P54
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,1],[0,0,0,1,0,0,0],[-2,0,-2,0,1,0,2],[-1,0,-1,0,0,1,1],[0,0,0,0,0,0,1],[1,0,1,0,0,0,-1]] (target:=M7171) (by rfl) n7171
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,-2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M7183 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,4),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,4)]
theorem n7183 : R M7183 G := by
  apply branch u v required M7183 false P112
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,1,0],[1,0,1,0,1,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,0,0,-1,0,0],[-2,0,0,0,-2,-2,1],[-1,0,0,0,-1,-1,0]] (target:=M7181) (by rfl) n7181
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M7219 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,-2,0)]
theorem n7219 : R M7219 G := by
  apply branch u v required M7219 false P27
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,0,0,1,-1],[0,0,0,0,0,1,0],[-1,0,0,0,-1,1,0],[-1,0,0,0,-1,1,-1]] (target:=M7216) (by rfl) n7216
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
def M7230 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n7230 : R M7230 G := by
  apply branch u v required M7230 false P99
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[1,1,1,0,0,0,-1],[0,0,0,1,0,0,0],[-2,-2,0,0,1,0,1],[1,1,0,0,0,1,-1],[-1,-1,0,0,0,0,1],[-2,-2,0,0,0,0,1]] (target:=M7226) (by rfl) n7226
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,2,-1] (by decide +kernel) (by rfl)
def M7285 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,4)]
theorem n7285 : R M7285 G := by
  apply branch u v required M7285 false P110
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,1,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,1,0],[-1,0,-1,0,0,0,0],[-2,0,-2,0,0,-2,1],[-1,0,-1,0,0,-1,0]] (target:=M7279) (by rfl) n7279
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,0,0] (by decide +kernel) (by rfl)
def M7301 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-6,4)]
theorem n7301 : R M7301 G := by
  apply branch u v required M7301 false P82
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,-2,0,0,0],[1,0,1,1,0,0,0],[0,0,0,1,0,0,0],[-1,0,0,-1,1,0,0],[2,0,0,2,0,1,0],[3,0,0,3,0,0,1],[1,0,0,1,0,0,0]] (target:=M7298) (by rfl) n7298
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,0,3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
def M7313 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-10)]
theorem n7313 : R M7313 G := by
  apply branch u v required M7313 false P46
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[4,1,0,4,0,-4,0,2],[3,0,1,3,0,-3,0,1],[0,0,0,1,0,0,0,0],[1,0,0,1,1,-1,0,0],[1,0,0,1,0,0,0,0],[4,0,0,4,0,-4,1,2],[3,0,0,3,0,-3,0,2],[5,0,0,5,0,-5,0,3]] (target:=M7310) (by rfl) n7310
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,0,4,0,4,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,-4,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
def M7330 : List V := [(1,0,0,0,0,0,0,14),(0,1,0,0,0,0,0,18),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,6),(0,0,0,0,2,0,0,6),(0,0,0,0,0,2,0,18),(0,0,0,0,0,0,2,10),(0,0,0,0,0,0,0,20)]
theorem n7330 : R M7330 G := by
  apply branch u v required M7330 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,1,0,-2],[1,0,2,0,0,-1,1,0,-2],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[1,0,1,0,0,-1,2,0,-2],[1,0,1,0,0,-1,1,1,-2],[-1,0,-1,0,0,1,-1,0,2]] (target:=M7329) (by rfl) n7329
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-21,-1,0,-21,0,21,0,-21,7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,-1,0,0,-7,7,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [7,-8,7,0,0,0,7,0,-7] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-7,6,0,-7,0,0,0,-7,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0,0,0,-1],[-1,1,1,0,-1,0,0,0,-1],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[-1,1,0,0,-1,0,1,0,-1],[-1,1,0,0,-1,0,0,1,-1],[1,-1,0,0,1,0,0,0,1]] (target:=M7329) (by rfl) n7329
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,2,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,-2,2,0,0,-2,1] (by decide +kernel) (by rfl)
def M7348 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-4),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,4)]
theorem n7348 : R M7348 G := by
  apply branch u v required M7348 false P113
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,-1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,0,0,1,0,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[-1,0,1,-1,0,0,0],[-1,0,1,-1,0,-1,1],[-1,0,1,-1,0,-1,0]] (target:=M7347) (by rfl) n7347
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
def M7356 : List V := [(1,0,0,0,0,0,2,-2),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,0,-2),(0,0,0,0,2,0,-2,2),(0,0,0,0,0,2,-4,4)]
theorem n7356 : R M7356 G := by
  apply branch u v required M7356 false P14
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,0],[-1,0,1,1,-1,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,-1,1,0,0],[2,0,0,-2,2,-2,1],[1,0,0,-1,1,-1,0]] (target:=M7355) (by rfl) n7355
def M7367 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,4,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,8,-10)]
theorem n7367 : R M7367 G := by
  apply branch u v required M7367 false P10
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-4,0,0,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,1,0,-1],[-2,0,1,2,-2,2,0,-1],[0,0,0,1,0,0,0,0],[-3,0,0,3,-2,3,0,-1],[-3,0,0,3,-3,4,0,-1],[-4,0,0,4,-4,4,1,-1],[-1,0,0,1,-1,1,0,0],[-4,0,0,4,-4,4,0,-1]] (target:=M7366) (by rfl) n7366
def M7377 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-4,2),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-6,2)]
theorem n7377 : R M7377 G := by
  apply branch u v required M7377 false P87
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,1,-1],[1,-1,2,0,0,1,-1],[0,0,0,1,0,0,0],[2,-2,2,0,1,2,-2],[2,-2,2,0,0,3,-2],[3,-3,3,0,0,3,-2],[1,-1,1,0,0,1,-1]] (target:=M7375) (by rfl) n7375
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1] (by decide +kernel) (by rfl)
def M7388 : List V := [(1,0,0,0,0,2,0,-4),(0,1,0,0,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,-6),(0,0,0,0,2,2,0,-6),(0,0,0,0,0,4,0,-10),(0,0,0,0,0,0,2,-6)]
theorem n7388 : R M7388 G := by
  apply branch u v required M7388 false P24
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,0,-1,-1],[-1,1,1,-1,0,0,-1,-1],[0,0,0,1,0,0,0,0],[-1,1,0,-1,1,0,-1,-1],[-1,1,0,-1,0,1,-1,-1],[-1,1,0,-1,0,0,0,-1],[-2,2,0,-2,0,0,-1,-1],[-2,2,0,-2,0,0,-1,-2]] (target:=M7386) (by rfl) n7386
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M7397 : List V := [(1,0,0,0,0,2,0,-2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-2,0,2),(0,0,0,0,2,-2,0,2),(0,0,0,0,0,0,2,-4)]
theorem n7397 : R M7397 G := by
  apply branch u v required M7397 false P23
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,0,-1,-1,0],[0,0,0,1,0,0,0],[-1,1,0,0,0,-1,0],[-1,1,0,0,-1,0,0],[-1,1,0,0,-1,-1,0],[0,0,0,0,0,0,1]] (target:=M7395) (by rfl) n7395
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
def M7418 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,0,0),(0,0,0,0,2,2,0,-4),(0,0,0,0,0,4,-2,-2)]
theorem n7418 : R M7418 G := by
  apply branch u v required M7418 false P97
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[-2,-2,1,0,0,0,1],[0,0,0,1,0,0,0],[1,1,0,0,1,0,-1],[1,1,0,0,0,1,-1],[-1,-1,0,0,0,0,1],[-2,-2,0,0,0,0,1]] (target:=M7413) (by rfl) n7413
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M7426 : List V := [(1,0,0,0,0,0,6,-4),(0,1,0,0,0,0,8,-6),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-10)]
theorem n7426 : R M7426 G := by
  apply branch u v required M7426 false P31
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,-1],[3,0,4,0,0,-3,0,-2],[0,0,0,1,0,0,0,0],[4,0,4,0,1,-4,0,-2],[4,0,4,0,0,-3,0,-2],[2,0,2,0,0,-2,1,-1],[3,0,3,0,0,-3,0,-1],[5,0,5,0,0,-5,0,-2]] (target:=M7422) (by rfl) n7422
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
def M7471 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,6,-2,0,-4),(0,0,0,0,0,0,2,-2)]
theorem n7471 : R M7471 G := by
  apply branch u v required M7471 false P39
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[2,0,1,2,0,-2,0],[-2,0,0,-1,0,1,0],[0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0],[-3,0,0,-3,0,2,0],[0,0,0,0,0,0,1]] (target:=M7466) (by rfl) n7466
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-2,0,1,0,-2,0,0],[2,0,0,1,2,-1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[3,0,0,0,3,-1,0],[0,0,0,0,0,0,1]] (target:=M7469) (by rfl) n7469
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [2,-2,3,-1,0,-1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1,0,-1],[2,-2,1,0,2,0,-2],[-2,2,0,1,-2,-1,2],[0,0,0,0,1,0,0],[-1,1,0,0,-1,0,1],[-3,3,0,0,-3,-1,3],[0,0,0,0,0,0,1]] (target:=M7466) (by rfl) n7466
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,1,0] (by decide +kernel) (by rfl)
def M7493 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,8),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7493 : R M7493 G := by
  apply branch u v required M7493 false P15
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,0,-2,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[-1,0,1,0,-1,0,1,0],[0,0,0,0,0,0,1,0],[-1,0,1,0,-1,-1,1,1],[-1,0,1,0,-1,-1,1,0]] (target:=M5590) (by rfl) n5590
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
def M7513 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,2,-2,0,2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n7513 : R M7513 G := by
  apply branch u v required M7513 false P86
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,0,1],[-2,0,1,-2,0,1,2],[-1,0,0,0,0,0,1],[0,0,0,0,1,0,0],[-1,0,0,-1,0,1,1],[-2,0,0,-2,0,1,2],[0,0,0,0,0,0,1]] (target:=M7510) (by rfl) n7510
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
def M7525 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,2,2,0,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,2,-4,-2),(0,0,0,0,0,4,-2,-2)]
theorem n7525 : R M7525 G := by
  apply branch u v required M7525 false P43
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[2,0,3,0,0,-1,-1],[3,0,3,1,0,-2,-1],[0,0,0,0,1,0,0],[3,0,3,0,0,-1,-1],[2,0,2,0,0,-1,0],[4,0,4,0,0,-2,-1]] (target:=M7521) (by rfl) n7521
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-1,-3,3,1,3] (by decide +kernel) (by rfl)
def M7532 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-2,-2),(0,0,0,0,0,2,0,-2)]
theorem n7532 : R M7532 G := by
  apply branch u v required M7532 false P31
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[0,0,1,0,0,0,0],[1,0,1,1,0,-1,0],[0,0,0,0,1,0,0],[1,0,1,0,0,0,0],[0,0,0,0,0,0,1],[2,0,2,0,0,-1,0]] (target:=M7528) (by rfl) n7528
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,-2,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M7541 : List V := [(1,0,0,0,0,4,0,-2),(0,1,0,0,0,4,2,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,6,-2,-4)]
theorem n7541 : R M7541 G := by
  apply branch u v required M7541 false P42
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,-1],[1,0,2,0,0,-1,-1],[2,0,2,1,0,-2,-1],[0,0,0,0,1,0,0],[2,0,2,0,0,-1,-1],[1,0,1,0,0,-1,0],[3,0,3,0,0,-3,-1]] (target:=M7536) (by rfl) n7536
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,3,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M7555 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,2,2,-4,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,2,-6,0),(0,0,0,0,0,4,-6,2)]
theorem n7555 : R M7555 G := by
  apply branch u v required M7555 false P37
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[2,0,3,0,0,-1,-1],[3,0,3,1,0,-2,-1],[0,0,0,0,1,0,0],[3,0,3,0,0,-1,-1],[2,0,2,0,0,-1,0],[4,0,4,0,0,-2,-1]] (target:=M7550) (by rfl) n7550
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,2,-2,-1,-1] (by decide +kernel) (by rfl)
def M7592 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,0,-2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,-6,2),(0,0,0,0,0,2,-4,2)]
theorem n7592 : R M7592 G := by
  apply branch u v required M7592 false P75
  apply ten
  · exact castRows u v required _ [[1,2,0,0,0,-1,0],[0,0,1,0,0,0,0],[1,1,0,1,0,-1,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[2,2,0,0,0,-1,1],[2,2,0,0,0,-1,0]] (target:=M7587) (by rfl) n7587
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1,1,0] (by decide +kernel) (by rfl)
def M7616 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,4,-2),(0,0,1,0,0,0,-4,6),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,-6,4)]
theorem n7616 : R M7616 G := by
  apply branch u v required M7616 false P25
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,1,1,0,0,-1,0],[-1,-1,0,1,0,1,0],[0,0,0,0,1,0,0],[1,1,0,0,0,0,0],[-1,-1,0,0,0,1,1],[1,1,0,0,0,-1,0]] (target:=M7609) (by rfl) n7609
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,0,3,0,0,-2,2],[-2,0,-2,1,0,2,-2],[1,0,1,0,1,-1,1],[0,0,0,0,0,1,0],[-3,0,-3,0,0,3,-2],[-1,0,-1,0,0,1,-1]] (target:=M7612) (by rfl) n7612
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0] (by decide +kernel) (by rfl)
def M7649 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,4,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,-2,0,-2)]
theorem n7649 : R M7649 G := by
  apply branch u v required M7649 false P21
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,-1,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M7630) (by rfl) n7630
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0,-1],[0,0,1,0,0,0],[-1,1,-1,1,0,-1],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-2,2,-2,0,0,-1]] (target:=M7639) (by rfl) n7639
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,1],[-1,1,0,-1,0,0]] (target:=M7646) (by rfl) n7646
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2,-1] (by decide +kernel) (by rfl)
def M7663 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7663 : R M7663 G := by
  apply branch u v required M7663 false P12
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,-1,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7657) (by rfl) n7657
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,-1,1,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7658) (by rfl) n7658
  · exact castRows u v required _ [[1,0,0,1,0,0,1],[1,-1,1,1,0,0,1],[0,0,0,1,0,0,0],[1,-1,0,1,1,0,1],[0,0,0,0,0,1,0],[2,-2,0,2,1,0,2],[0,0,0,0,0,0,1]] (target:=M7659) (by rfl) n7659
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,1,-1,1] (by decide +kernel) (by rfl)
def M7673 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,0,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7673 : R M7673 G := by
  apply branch u v required M7673 false P78
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,-1,0],[1,0,1,1,0,1,0],[-1,0,0,0,0,-1,0],[0,0,0,0,1,0,0],[1,0,0,1,0,1,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7666) (by rfl) n7666
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,0,1,0,1],[0,0,0,0,0,0,1]] (target:=M7670) (by rfl) n7670
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,1,-1] (by decide +kernel) (by rfl)
def M7681 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,0,2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,2,0),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,0,2)]
theorem n7681 : R M7681 G := by
  apply branch u v required M7681 false P78
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7676) (by rfl) n7676
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[1,0,0,1,0,0,1],[0,0,0,0,0,0,1]] (target:=M7678) (by rfl) n7678
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,-1] (by decide +kernel) (by rfl)
def M7732 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,0,-2),(0,0,1,0,2,0,0,-4),(0,0,0,1,0,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,2)]
theorem n7732 : R M7732 G := by
  apply branch u v required M7732 false P52
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0,0,0],[1,-1,1,1,0,0,0],[1,-1,0,2,0,0,0],[0,0,0,0,1,0,0],[-1,1,0,-1,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M7729) (by rfl) n7729
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,0,-1] (by decide +kernel) (by rfl)
def M7736 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,4,-2)]
theorem n7736 : R M7736 G := by
  exact symmetry u v required M7736 M4533 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0,-2,0,0],[-1,0,1,0,0,0,0],[-1,1,0,0,-1,0,0],[-1,0,0,1,-1,0,0],[0,0,0,0,1,0,0],[0,0,0,0,1,0,1],[0,0,0,0,0,1,0]] (by rfl) n4533
def M7755 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,4,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n7755 : R M7755 G := by
  apply branch u v required M7755 false P9
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1,0,0],[0,0,1,0,0,0,0],[-1,0,1,1,-1,-1,0],[0,0,0,0,1,0,0],[1,0,-1,0,1,1,0],[0,0,0,0,0,0,1],[2,0,-2,0,2,1,0]] (target:=M7754) (by rfl) n7754
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M7801 : List V := [(1,0,0,0,0,0,0,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,6),(0,0,0,1,0,0,0,8),(0,0,0,0,2,0,0,-4),(0,0,0,0,0,2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n7801 : R M7801 G := by
  apply branch u v required M7801 false P13
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,1,0,0,0,0,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,-2,0,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-3,0,2,0,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0],[1,0,-1,0,1,0,1,0],[0,0,0,0,0,0,1,0],[1,0,-1,0,1,-1,1,1],[1,0,-1,0,1,-1,1,0]] (target:=M7800) (by rfl) n7800
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
#print axioms n6858
end Sun34.PaperC.Five
