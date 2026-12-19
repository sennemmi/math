import CGenF5Level8
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M8228 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n8228 : R M8228 G := by
  apply branch u v required M8228 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,-1],[0,0,0,1,0],[1,0,1,0,1],[0,0,0,0,1]] (target:=M8220) (by rfl) n8220
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M5597) (by rfl) n5597
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,0,1,0],[-1,0,1,-1,1],[0,0,0,0,1]] (target:=M6321) (by rfl) n6321
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M8227) (by rfl) n8227
def M8272 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,2,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,4,-2,0,0)]
theorem n8272 : R M8272 G := by
  apply branch u v required M8272 false P15
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M8230) (by rfl) n8230
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-2,2,-1,0,0],[-1,1,-1,1,0],[-2,2,-2,0,1],[1,-1,1,0,0]] (target:=M8254) (by rfl) n8254
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8270) (by rfl) n8270
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M8273 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,6,-2),(0,0,1,0,0,-2,4,0),(0,0,0,0,2,0,-2,0)]
theorem n8273 : R M8273 G := by
  exact symmetry u v required M8273 M1658 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] (by rfl) n1658
def M8367 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,2,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,6,-2,0,-2)]
theorem n8367 : R M8367 G := by
  apply branch u v required M8367 false P15
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M8294) (by rfl) n8294
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-2,2,-1,0,0],[-1,1,-1,1,0],[-3,3,-3,0,1],[1,-1,1,0,0]] (target:=M8311) (by rfl) n8311
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M8355) (by rfl) n8355
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0],[2,0,-1,2,0],[1,0,-1,2,0],[3,0,-3,3,1],[-1,0,1,-1,0]] (target:=M8365) (by rfl) n8365
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M8509 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,2,-2,2,0),(0,0,0,1,-2,0,2,2)]
theorem n8509 : R M8509 G := by
  apply branch u v required M8509 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[0,0,1,0,0],[-1,-1,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M8435) (by rfl) n8435
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,1,1,0],[1,0,1,0,1],[-1,0,-1,0,0]] (target:=M8446) (by rfl) n8446
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M8464) (by rfl) n8464
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M8488) (by rfl) n8488
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[1,0,-1,1,1],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M8508) (by rfl) n8508
  · exact castRows u v required _ [[1,1,0,-1,1],[0,0,1,0,0],[1,0,0,0,1],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M8435) (by rfl) n8435
def M8770 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,-2,2),(0,0,1,0,0,-2,2,2),(0,0,0,0,2,0,0,-2)]
theorem n8770 : R M8770 G := by
  apply branch u v required M8770 false P13
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M8732) (by rfl) n8732
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M8737) (by rfl) n8737
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M8769) (by rfl) n8769
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M8878 : List V := [(1,0,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n8878 : R M8878 G := by
  apply branch u v required M8878 false P8
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,-1,0,1,0]] (target:=M8877) (by rfl) n8877
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7304) (by rfl) n7304
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7581) (by rfl) n7581
  · exact castRows u v required _ [[-1,1,1,-1,1],[0,0,1,0,0],[0,0,0,1,0],[1,0,-1,1,0],[1,0,-1,1,-1]] (target:=M7411) (by rfl) n7411
def M8942 : List V := [(1,0,0,0,0,0,4,-2),(0,0,1,0,0,-2,6,-2),(0,0,0,1,0,-2,8,-4),(0,0,0,0,2,0,-4,2)]
theorem n8942 : R M8942 G := by
  apply branch u v required M8942 false P15
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8891) (by rfl) n8891
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M8895) (by rfl) n8895
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8918) (by rfl) n8918
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M8940) (by rfl) n8940
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,2,-2,-1] (by decide +kernel) (by rfl)
def M9020 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,6,-2),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,4,-2)]
theorem n9020 : R M9020 G := by
  apply branch u v required M9020 false P15
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[-1,0,-1,0,1],[-1,0,-1,0,0]] (target:=M8969) (by rfl) n8969
  · exact castRows u v required _ [[-1,1,0,-1,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M8980) (by rfl) n8980
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[1,-1,1,1,0],[1,-1,1,0,1],[-1,1,-1,0,0]] (target:=M9004) (by rfl) n9004
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[1,0,-1,1,0]] (target:=M9018) (by rfl) n9018
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,-2] (by decide +kernel) (by rfl)
def M9126 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,0,2,0,0)]
theorem n9126 : R M9126 G := by
  apply branch u v required M9126 false P21
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[-1,1,-1,1,0],[0,0,0,0,1],[-1,1,-1,0,0]] (target:=M9054) (by rfl) n9054
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M9114) (by rfl) n9114
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,-1],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M9115) (by rfl) n9115
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[-1,0,1,1,-1],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M9125) (by rfl) n9125
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M9302 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,2,2,-2,0)]
theorem n9302 : R M9302 G := by
  apply branch u v required M9302 false P12
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[1,-1,0,0,1]] (target:=M9244) (by rfl) n9244
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,-1,1,1],[0,0,0,0,1],[1,0,-1,0,1]] (target:=M9277) (by rfl) n9277
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,1],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M9301) (by rfl) n9301
def M9573 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,0,4),(0,0,0,1,-2,2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n9573 : R M9573 G := by
  apply branch u v required M9573 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0],[0,0,1,0,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[-1,0,0,-1,0,0],[0,0,0,0,0,1]] (target:=M9563) (by rfl) n9563
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,1],[-1,1,0,-1,1,1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M9567) (by rfl) n9567
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,-1,1,0],[0,0,0,0,0,1]] (target:=M9572) (by rfl) n9572
def M9748 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,0,0,2,-2,0)]
theorem n9748 : R M9748 G := by
  apply branch u v required M9748 false P59
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[1,1,1,0,-1],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M9681) (by rfl) n9681
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,0,1],[0,0,0,0,1]] (target:=M9714) (by rfl) n9714
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M9746) (by rfl) n9746
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M9747) (by rfl) n9747
def M9926 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,2,-2,2,0)]
theorem n9926 : R M9926 G := by
  apply branch u v required M9926 false P17
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M9769) (by rfl) n9769
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,1],[-1,0,0,-1,0]] (target:=M9884) (by rfl) n9884
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[0,0,0,1,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M9897) (by rfl) n9897
  · exact castRows u v required _ [[1,0,0,0,1],[1,-1,1,0,1],[0,0,0,1,0],[1,-1,0,0,2],[-1,1,0,0,-1]] (target:=M9923) (by rfl) n9923
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M10095 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,-2,4,0)]
theorem n10095 : R M10095 G := by
  apply branch u v required M10095 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,1],[-1,0,0,-1,0]] (target:=M10039) (by rfl) n10039
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,-1],[-1,0,0,1,-1],[-1,0,0,0,0],[-1,0,0,0,-1]] (target:=M10056) (by rfl) n10056
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,0,1],[1,-1,1,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M10081) (by rfl) n10081
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,2,0,-1],[-1,0,1,1,-1],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M10094) (by rfl) n10094
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,-1],[-1,0,0,2,-1],[-1,0,0,1,0],[-1,0,0,1,-1]] (target:=M10039) (by rfl) n10039
def M10122 : List V := [(1,0,0,0,0,0,0,2),(0,1,-1,0,0,0,-2,2),(0,0,0,1,0,-2,0,4),(0,0,0,0,2,0,0,-2)]
theorem n10122 : R M10122 G := by
  apply branch u v required M10122 false P7
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[0,0,0,0,1],[-1,0,0,-1,0]] (target:=M10099) (by rfl) n10099
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,1,0],[1,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M10121) (by rfl) n10121
def M10234 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,4,-2,-2,2),(0,0,0,1,4,-2,0,0),(0,0,0,0,6,-4,-4,2)]
theorem n10234 : R M10234 G := by
  apply branch u v required M10234 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1,0],[0,0,1,0,0,0],[-2,2,0,1,-2,0],[-2,2,0,0,-1,0],[-2,2,0,0,-2,1],[-3,3,0,0,-3,1]] (target:=M10228) (by rfl) n10228
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,0,0,1,-1],[-1,0,1,1,-1,1],[-1,0,1,0,0,1],[-2,0,2,0,-2,3],[-1,0,1,0,-1,1]] (target:=M10232) (by rfl) n10232
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[-1,0,0,2,-1,0],[-1,0,0,1,0,0],[-2,0,0,2,-2,1],[-1,0,0,1,-1,0]] (target:=M10233) (by rfl) n10233
def M10313 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,2,0,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,4,-2,0,-2)]
theorem n10313 : R M10313 G := by
  exact symmetry u v required M10313 M3482 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,1,0,0,0],[0,0,0,0,1]] (by rfl) n3482
def M10489 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,1,4,2,0,-4)]
theorem n10489 : R M10489 G := by
  apply branch u v required M10489 false P15
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M10453) (by rfl) n10453
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,-1,1,0],[0,0,0,0,1],[1,-1,1,0,0]] (target:=M10468) (by rfl) n10468
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[0,0,0,1,0],[2,-2,0,2,1],[-1,1,0,-1,0]] (target:=M10487) (by rfl) n10487
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,1,-1],[-1,1,0,0,0],[1,-1,0,0,1]] (target:=M10453) (by rfl) n10453
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
def M10575 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,6,0,0,-4)]
theorem n10575 : R M10575 G := by
  apply branch u v required M10575 false P23
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0],[-2,0,1,-2,0],[-1,0,0,0,0],[-3,0,0,-3,1],[1,0,0,1,0]] (target:=M10513) (by rfl) n10513
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M10533) (by rfl) n10533
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0],[2,0,-1,2,0],[1,0,-1,2,0],[3,0,-3,3,1],[-1,0,1,-1,0]] (target:=M10550) (by rfl) n10550
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1],[-2,0,1,2,-2],[-1,0,0,2,-1],[-3,0,0,3,-2],[1,0,0,-1,1]] (target:=M10574) (by rfl) n10574
def M10653 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,-2,0,0,2),(0,0,1,-1,-4,0,2,2),(0,0,0,0,0,2,0,-2)]
theorem n10653 : R M10653 G := by
  apply branch u v required M10653 false P35
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[1,1,1,0,1],[1,1,0,1,1],[1,1,0,0,1],[0,0,0,0,1]] (target:=M10625) (by rfl) n10625
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,0],[-1,0,0,1,0],[-1,0,0,0,0],[0,0,0,0,1]] (target:=M10649) (by rfl) n10649
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,1],[-1,1,0,0,1],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M10651) (by rfl) n10651
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,0],[1,0,0,0,0],[1,0,0,-1,0],[0,0,0,0,1]] (target:=M10625) (by rfl) n10625
def M10661 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,2,0,0),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0)]
theorem n10661 : R M10661 G := by
  exact symmetry u v required M10661 M1374 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] (by rfl) n1374
def M10723 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,-2,0,0)]
theorem n10723 : R M10723 G := by
  apply branch u v required M10723 false P19
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-2,-2,1,0,0],[0,0,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M10695) (by rfl) n10695
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,0],[0,0,0,0,1]] (target:=M10702) (by rfl) n10702
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M10721) (by rfl) n10721
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,0],[2,0,1,-2,0],[0,0,0,1,0],[-1,0,0,1,1],[-1,0,0,1,0]] (target:=M10695) (by rfl) n10695
def M10764 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2)]
theorem n10764 : R M10764 G := by
  apply branch u v required M10764 false P21
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-1,-1,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,1,0,0,0]] (target:=M10726) (by rfl) n10726
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M10727) (by rfl) n10727
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M10733) (by rfl) n10733
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M10761) (by rfl) n10761
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M10763) (by rfl) n10763
  · exact castRows u v required _ [[1,1,0,-1,1],[1,0,1,-1,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M10726) (by rfl) n10726
def M10810 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,-2,0,0)]
theorem n10810 : R M10810 G := by
  apply branch u v required M10810 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[1,0,1,0,1],[1,0,1,0,0]] (target:=M10784) (by rfl) n10784
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-2,2,-1,0,0],[-2,2,-2,1,0],[1,-1,1,0,1],[1,-1,1,0,0]] (target:=M10787) (by rfl) n10787
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M10800) (by rfl) n10800
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0],[2,0,-1,2,0],[2,0,-2,3,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M10809) (by rfl) n10809
def M10921 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2)]
theorem n10921 : R M10921 G := by
  apply branch u v required M10921 false P12
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M10835) (by rfl) n10835
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0],[0,0,1,0,0],[-2,2,0,-1,0],[-2,2,0,-2,1],[1,-1,0,1,0]] (target:=M10866) (by rfl) n10866
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,-1,1,0]] (target:=M10887) (by rfl) n10887
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,-1,0,1]] (target:=M10919) (by rfl) n10919
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M10920) (by rfl) n10920
def M10969 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2)]
theorem n10969 : R M10969 G := by
  apply branch u v required M10969 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M10945) (by rfl) n10945
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,1,-1],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M10955) (by rfl) n10955
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0],[-1,1,1,-1,0],[-2,2,0,-1,0],[-2,2,0,-2,1],[1,-1,0,1,0]] (target:=M10866) (by rfl) n10866
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[1,0,-1,1,0]] (target:=M10955) (by rfl) n10955
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,1,-1],[-1,0,1,0,0],[1,0,-1,0,1]] (target:=M10968) (by rfl) n10968
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M11012 : List V := [(1,0,0,0,0,-2,4,0),(0,0,1,0,0,-4,6,0),(0,0,0,1,0,-4,4,2),(0,0,0,0,2,2,-4,0)]
theorem n11012 : R M11012 G := by
  apply branch u v required M11012 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[-1,0,-1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M10988) (by rfl) n10988
  · exact castRows u v required _ [[-1,1,0,-1,0],[-1,0,1,-1,0],[-1,0,0,0,0],[0,0,0,0,1],[-1,0,0,-1,0]] (target:=M880) (by rfl) n880
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[0,0,0,0,1],[-1,1,-1,0,0]] (target:=M880) (by rfl) n880
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M11011) (by rfl) n11011
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M5937) (by rfl) n5937
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
def M11159 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,2,0),(0,0,1,0,4,-4,2,0),(0,0,0,1,4,-4,0,2)]
theorem n11159 : R M11159 G := by
  apply branch u v required M11159 false P21
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-1,-1,1,0,0],[-2,-2,0,1,0],[-2,-2,0,0,1],[1,1,0,0,0]] (target:=M11098) (by rfl) n11098
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[1,0,0,1,0]] (target:=M11104) (by rfl) n11104
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M11123) (by rfl) n11123
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,1,-1],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M11156) (by rfl) n11156
  · exact castRows u v required _ [[-1,1,1,-1,0],[-1,0,2,-1,0],[-2,0,2,-1,0],[-2,0,2,-2,1],[1,0,-1,1,0]] (target:=M11157) (by rfl) n11157
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1],[1,0,1,-1,1],[2,0,0,-1,2],[2,0,0,-2,3],[-1,0,0,1,-1]] (target:=M11098) (by rfl) n11098
def M11188 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,-2,0,4,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,0,2,-2,0)]
theorem n11188 : R M11188 G := by
  apply branch u v required M11188 false P56
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[-2,-2,1,0,2],[-1,-1,0,1,1],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M11168) (by rfl) n11168
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,1],[-1,0,0,0,1],[-1,0,0,-1,1],[0,0,0,0,1]] (target:=M11175) (by rfl) n11175
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,0],[-1,1,0,1,0],[-1,1,0,0,0],[0,0,0,0,1]] (target:=M11186) (by rfl) n11186
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[2,0,1,-2,0],[1,0,0,0,0],[-1,0,0,1,1],[-1,0,0,1,0]] (target:=M11168) (by rfl) n11168
def M11275 : List V := [(1,0,0,0,0,-2,2,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,2,-2,0)]
theorem n11275 : R M11275 G := by
  apply branch u v required M11275 false P36
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,-1,0,0,1]] (target:=M2449) (by rfl) n2449
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,1],[-1,0,0,0,1],[-1,0,0,-1,1],[0,0,0,0,1]] (target:=M11218) (by rfl) n11218
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,1],[-1,0,0,1,1],[-1,0,0,0,1],[0,0,0,0,1]] (target:=M11244) (by rfl) n11244
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[-1,1,-1,0,0],[0,0,0,0,1]] (target:=M11261) (by rfl) n11261
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M2449) (by rfl) n2449
  · exact castRows u v required _ [[-1,1,1,0,0],[1,0,0,0,0],[0,0,0,1,0],[1,0,-1,0,1],[-1,0,1,0,0]] (target:=M11273) (by rfl) n11273
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,0] (by decide +kernel) (by rfl)
def M11304 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,0,2,2,0)]
theorem n11304 : R M11304 G := by
  apply branch u v required M11304 false P78
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,1,0,1]] (target:=M11291) (by rfl) n11291
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,0,1,0,1]] (target:=M11303) (by rfl) n11303
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
def M11318 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,-4,0),(0,0,1,0,0,0,-6,0),(0,0,0,1,0,0,-8,2),(0,0,0,0,0,2,-4,0)]
theorem n11318 : R M11318 G := by
  apply branch u v required M11318 false P78
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,-2,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,-1],[-1,0,0,0,0,-1],[-1,0,0,-1,1,-1],[-1,0,0,-1,0,0],[-1,0,0,-1,0,-1]] (target:=M11307) (by rfl) n11307
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,-1,0,-1],[-1,1,0,0,0,-1],[-1,1,0,-1,1,-1],[-1,1,0,-1,0,0],[-1,1,0,-1,0,-1]] (target:=M11317) (by rfl) n11317
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,1,0,-1,0],[-1,1,0,1,-1,0],[-1,1,0,0,0,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M11307) (by rfl) n11307
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,-1,2,-2,2] (by decide +kernel) (by rfl)
def M11326 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,-2,0),(0,0,1,0,2,-2,0,0),(0,0,0,1,2,-2,-2,2)]
theorem n11326 : R M11326 G := by
  apply branch u v required M11326 false P62
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-1,-1,1,0,0],[-1,-1,0,1,0],[-1,-1,0,0,1],[1,1,0,0,0]] (target:=M11261) (by rfl) n11261
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0],[-1,0,2,-1,0],[-1,0,1,0,0],[-1,0,1,-1,1],[1,0,-1,1,0]] (target:=M11324) (by rfl) n11324
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
#print axioms n8228
end Sun34.PaperC.Five
