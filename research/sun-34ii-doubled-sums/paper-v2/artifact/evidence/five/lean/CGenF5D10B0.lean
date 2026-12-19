import CGenF5Level9
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M799 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n799 : R M799 G := by
  apply branch u v required M799 false P18
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[1,1,1,0],[1,1,0,1],[1,1,0,0]] (target:=M74) (by rfl) n74
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,-1,0],[0,0,1,0],[0,0,0,1]] (target:=M582) (by rfl) n582
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M583) (by rfl) n583
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (target:=M795) (by rfl) n795
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
def M1725 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,0,0,2,-2,0,0)]
theorem n1725 : R M1725 G := by
  apply branch u v required M1725 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[1,0,1,1],[1,0,1,0]] (target:=M1585) (by rfl) n1585
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0],[-2,2,-1,0],[1,-1,1,1],[1,-1,1,0]] (target:=M1588) (by rfl) n1588
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,-1],[0,0,0,1]] (target:=M1658) (by rfl) n1658
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M1723) (by rfl) n1723
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
def M1954 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,0,2,-2,0,0)]
theorem n1954 : R M1954 G := by
  apply branch u v required M1954 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[1,0,1,1],[1,0,1,0]] (target:=M1822) (by rfl) n1822
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0],[-2,2,-1,0],[1,-1,1,1],[1,-1,1,0]] (target:=M1824) (by rfl) n1824
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,-1],[0,0,1,0],[0,0,0,1]] (target:=M1883) (by rfl) n1883
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M1953) (by rfl) n1953
def M2295 : List V := [(1,0,0,0,0,2,0,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2295 : R M2295 G := by
  apply branch u v required M2295 false P13
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[1,1,0,1],[1,1,0,0]] (target:=M1958) (by rfl) n1958
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M2051) (by rfl) n2051
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M2123) (by rfl) n2123
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0],[1,-1,2,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M2125) (by rfl) n2125
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M2194) (by rfl) n2194
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,0],[0,0,1,0],[0,0,0,1]] (target:=M2294) (by rfl) n2294
def M2551 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2551 : R M2551 G := by
  apply branch u v required M2551 false P19
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M2298) (by rfl) n2298
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M2351) (by rfl) n2351
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M2432) (by rfl) n2432
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,1],[0,0,0,1]] (target:=M2497) (by rfl) n2497
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[1,0,0,0],[0,0,0,1]] (target:=M2550) (by rfl) n2550
def M2816 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2816 : R M2816 G := by
  apply branch u v required M2816 false P22
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M2625) (by rfl) n2625
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (target:=M2661) (by rfl) n2661
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M2699) (by rfl) n2699
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,1],[0,0,1,0],[0,0,0,1]] (target:=M2761) (by rfl) n2761
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M2815) (by rfl) n2815
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
def M3464 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0)]
theorem n3464 : R M3464 G := by
  apply branch u v required M3464 false P7
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[1,0,0,1]] (target:=M2986) (by rfl) n2986
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,-1,0]] (target:=M3135) (by rfl) n3135
  · exact castRows u v required _ [[1,0,0,1],[0,0,1,0],[0,0,0,1],[-1,1,0,-1]] (target:=M3214) (by rfl) n3214
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M3284) (by rfl) n3284
  · exact castRows u v required _ [[-1,1,1,-1],[0,0,1,0],[0,0,0,1],[1,0,-1,1]] (target:=M3352) (by rfl) n3352
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,0]] (target:=M3420) (by rfl) n3420
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M3463) (by rfl) n3463
def M3983 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0)]
theorem n3983 : R M3983 G := by
  apply branch u v required M3983 false P12
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,0]] (target:=M3511) (by rfl) n3511
  · exact castRows u v required _ [[1,0,1,0],[1,-1,2,0],[0,0,0,1],[-1,1,-1,0]] (target:=M3512) (by rfl) n3512
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M3620) (by rfl) n3620
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (target:=M3790) (by rfl) n3790
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,0]] (target:=M3916) (by rfl) n3916
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M3982) (by rfl) n3982
def M4404 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2)]
theorem n4404 : R M4404 G := by
  apply branch u v required M4404 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,-1,0,0]] (target:=M3501) (by rfl) n3501
  · exact castRows u v required _ [[1,0,0,1,0],[-1,1,1,-1,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,-1,0]] (target:=M4388) (by rfl) n4388
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M4389) (by rfl) n4389
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1],[-1,0,1,1,-1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M4403) (by rfl) n4403
def M4969 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n4969 : R M4969 G := by
  apply branch u v required M4969 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,-1],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M4943) (by rfl) n4943
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,1],[0,0,0,1,0],[-1,1,0,0,1],[0,0,0,0,1]] (target:=M4961) (by rfl) n4961
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,0],[0,0,0,0,1]] (target:=M4968) (by rfl) n4968
  · exact castRows u v required _ [[1,1,-1,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M4943) (by rfl) n4943
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M5007 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,-4,0,2)]
theorem n5007 : R M5007 G := by
  apply branch u v required M5007 false P8
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M3024) (by rfl) n3024
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M4989) (by rfl) n4989
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,2,0,-1],[0,0,0,1,0],[-2,0,2,0,-1],[-1,0,1,0,-1]] (target:=M4990) (by rfl) n4990
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M5006) (by rfl) n5006
def M5113 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2)]
theorem n5113 : R M5113 G := by
  apply branch u v required M5113 false P15
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M5074) (by rfl) n5074
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,-1,0,0]] (target:=M5093) (by rfl) n5093
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M5111) (by rfl) n5111
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M5112) (by rfl) n5112
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1] (by decide +kernel) (by rfl)
def M5517 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,2,0),(0,0,0,0,4,-2,-2,0)]
theorem n5517 : R M5517 G := by
  apply branch u v required M5517 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[1,0,1,1],[1,0,1,0]] (target:=M5214) (by rfl) n5214
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,-1],[0,0,1,0],[1,-1,1,1],[2,-2,2,1]] (target:=M5217) (by rfl) n5217
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M5324) (by rfl) n5324
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M5393) (by rfl) n5393
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M5441) (by rfl) n5441
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[1,0,0,0],[0,0,0,1]] (target:=M5516) (by rfl) n5516
def M5857 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,0,1,0,0,0,2)]
theorem n5857 : R M5857 G := by
  apply branch u v required M5857 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M5567) (by rfl) n5567
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M5670) (by rfl) n5670
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M5715) (by rfl) n5715
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,-1]] (target:=M5812) (by rfl) n5812
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[1,0,0,1],[0,0,0,1]] (target:=M5856) (by rfl) n5856
def M6202 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,0,1,2,-2,0,2)]
theorem n6202 : R M6202 G := by
  apply branch u v required M6202 false P11
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[1,0,1,0]] (target:=M5899) (by rfl) n5899
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M5900) (by rfl) n5900
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M5953) (by rfl) n5953
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M6022) (by rfl) n6022
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[-1,0,1,-1]] (target:=M6120) (by rfl) n6120
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[1,0,0,1],[0,0,0,1]] (target:=M6201) (by rfl) n6201
def M6423 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,6,-2,-2,0)]
theorem n6423 : R M6423 G := by
  apply branch u v required M6423 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[1,0,0,1]] (target:=M6307) (by rfl) n6307
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,-1],[-1,1,0,0],[1,-1,0,1]] (target:=M6338) (by rfl) n6338
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1],[-2,0,3,-2],[-3,0,3,-2],[1,0,-1,1]] (target:=M6340) (by rfl) n6340
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M6422) (by rfl) n6422
def M6494 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,0,2,0,0),(0,0,0,1,4,-2,-2,2)]
theorem n6494 : R M6494 G := by
  apply branch u v required M6494 false P13
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-2,-2,1,0,0],[0,0,0,1,0],[-2,-2,0,0,1],[1,1,0,0,0]] (target:=M6446) (by rfl) n6446
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,1,0],[-1,0,0,0,0],[1,0,0,1,1],[1,0,0,1,0]] (target:=M6458) (by rfl) n6458
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[1,-1,1,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M4990) (by rfl) n4990
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,0,-1],[-2,2,1,0,-2],[0,0,0,1,0],[-2,2,0,0,-1],[1,-1,0,0,1]] (target:=M6470) (by rfl) n6470
  · exact castRows u v required _ [[1,1,-1,1,0],[2,0,-1,2,0],[0,0,0,1,0],[2,0,-2,2,1],[-1,0,1,-1,0]] (target:=M6470) (by rfl) n6470
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,-1],[0,0,0,1,0],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M6493) (by rfl) n6493
def M6704 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,2,-2,0),(0,0,0,1,4,-2,-2,2)]
theorem n6704 : R M6704 G := by
  apply branch u v required M6704 false P14
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0],[-2,-2,1,0,0],[-1,-1,0,1,0],[-2,-2,0,0,1],[1,1,0,0,0]] (target:=M6446) (by rfl) n6446
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M6659) (by rfl) n6659
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M6674) (by rfl) n6674
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[-1,0,1,-1,0]] (target:=M6703) (by rfl) n6703
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,-1],[0,0,0,1,0],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M6659) (by rfl) n6659
def M7048 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,-1,2,0,0,-2)]
theorem n7048 : R M7048 G := by
  apply branch u v required M7048 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-2,-2,1,0],[-1,-1,0,1],[1,1,0,0]] (target:=M6798) (by rfl) n6798
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[-1,0,0,-1]] (target:=M6908) (by rfl) n6908
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (target:=M6958) (by rfl) n6958
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[-1,1,0,-1]] (target:=M7025) (by rfl) n7025
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,1],[-1,1,0,0]] (target:=M7046) (by rfl) n7046
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1] (by decide +kernel) (by rfl)
def M7050 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n7050 : R M7050 G := by
  exact symmetry u v required M7050 M1473 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n1473
def M7275 : List V := [(1,0,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,-2,2,-2)]
theorem n7275 : R M7275 G := by
  apply branch u v required M7275 false P21
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7232) (by rfl) n7232
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M7241) (by rfl) n7241
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,0],[-1,1,0,-1,-1]] (target:=M7272) (by rfl) n7272
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1,1] (by decide +kernel) (by rfl)
def M8045 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,0,2),(0,0,0,0,0,0,2,-2)]
theorem n8045 : R M8045 G := by
  apply branch u v required M8045 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[1,1,0,0],[0,0,0,1]] (target:=M7088) (by rfl) n7088
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,-1],[0,0,1,0],[0,0,0,1]] (target:=M7830) (by rfl) n7830
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M7500) (by rfl) n7500
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0],[1,-1,2,0],[-1,1,-1,0],[0,0,0,1]] (target:=M7833) (by rfl) n7833
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,-1],[0,0,1,0],[0,0,0,1]] (target:=M7915) (by rfl) n7915
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[0,0,0,1]] (target:=M8044) (by rfl) n8044
def M8369 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,2,-2),(0,0,1,0,2,-2,2,0)]
theorem n8369 : R M8369 G := by
  apply branch u v required M8369 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-2,-2,1,0],[-1,-1,0,1],[1,1,0,0]] (target:=M8104) (by rfl) n8104
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[1,0,1,0]] (target:=M8216) (by rfl) n8216
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,-1],[-1,1,0,0],[1,-1,0,1]] (target:=M8228) (by rfl) n8228
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M8272) (by rfl) n8272
  · exact castRows u v required _ [[1,1,-1,1],[2,0,-1,2],[1,0,-1,2],[-1,0,1,-1]] (target:=M8273) (by rfl) n8273
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,0]] (target:=M8367) (by rfl) n8367
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1] (by decide +kernel) (by rfl)
def M8772 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,2,0,-2,0),(0,0,1,0,2,-2,2,0)]
theorem n8772 : R M8772 G := by
  apply branch u v required M8772 false P10
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[-1,-1,0,1],[1,1,0,0]] (target:=M8408) (by rfl) n8408
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,0,1],[-1,0,-1,0]] (target:=M8509) (by rfl) n8509
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (target:=M8561) (by rfl) n8561
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[1,0,-1,1]] (target:=M8702) (by rfl) n8702
  · exact castRows u v required _ [[1,1,-1,0],[1,0,0,0],[1,0,-1,1],[-1,0,1,0]] (target:=M8770) (by rfl) n8770
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0] (by decide +kernel) (by rfl)
def M9021 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,-2,4,0),(0,0,0,1,0,-2,6,-2),(0,0,0,0,2,0,-2,0)]
theorem n9021 : R M9021 G := by
  exact symmetry u v required M9021 M1723 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n1723
def M9574 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2),(0,0,0,1,-2,2,2,0)]
theorem n9574 : R M9574 G := by
  apply branch u v required M9574 false P103
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M9497) (by rfl) n9497
  · exact castRows u v required _ [[1,1,0,1,0],[0,0,1,0,0],[-1,0,0,0,0],[-1,0,0,-1,1],[-1,0,0,-1,0]] (target:=M9526) (by rfl) n9526
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[-1,0,1,1,-1],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M9561) (by rfl) n9561
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,0,2,-1],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M9573) (by rfl) n9573
def M9862 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,-2,2,2),(0,0,0,0,2,0,0,-2)]
theorem n9862 : R M9862 G := by
  exact symmetry u v required M9862 M6431 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n6431
def M10235 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,-2,2,2,0),(0,0,0,1,4,-2,0,0)]
theorem n10235 : R M10235 G := by
  apply branch u v required M10235 false P7
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0],[0,0,1,0,0],[-1,0,0,0,0],[2,0,0,2,1],[-1,0,0,-1,0]] (target:=M10155) (by rfl) n10155
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,1,0,0,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M10188) (by rfl) n10188
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[0,0,0,0,1],[1,0,-1,1,0]] (target:=M10221) (by rfl) n10221
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,1],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M10234) (by rfl) n10234
def M10346 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,0,-2),(0,0,1,0,2,0,2,-2),(0,0,0,1,4,-2,0,0)]
theorem n10346 : R M10346 G := by
  apply branch u v required M10346 false P20
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M10313) (by rfl) n10313
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[-1,0,0,0,0],[1,0,0,0,1]] (target:=M10323) (by rfl) n10323
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[-1,0,1,-1,0]] (target:=M10323) (by rfl) n10323
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,-1],[0,0,0,1,0],[-1,0,0,1,0],[1,0,0,-1,1]] (target:=M10345) (by rfl) n10345
def M10347 : List V := [(1,0,0,0,2,0,0,0),(0,1,-1,0,2,0,-2,0),(0,0,0,1,4,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n10347 : R M10347 G := by
  exact symmetry u v required M10347 M6958 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0],[0,0,1,-1],[0,1,0,0],[0,0,0,-1]] (by rfl) n6958
def M10654 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,-2,0,0,2),(0,0,1,-1,-4,0,2,2)]
theorem n10654 : R M10654 G := by
  apply branch u v required M10654 false P21
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,1],[-1,0,-1,0]] (target:=M10430) (by rfl) n10430
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M10489) (by rfl) n10489
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,-1],[-1,1,0,0],[-1,1,0,-1]] (target:=M10575) (by rfl) n10575
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1],[-1,0,2,-1],[-2,0,2,-1],[-1,0,1,-1]] (target:=M10612) (by rfl) n10612
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,0,-1,0]] (target:=M10653) (by rfl) n10653
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1] (by decide +kernel) (by rfl)
def M10765 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,-1,0,0,2,-2)]
theorem n10765 : R M10765 G := by
  apply branch u v required M10765 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[0,0,0,1],[1,1,0,0]] (target:=M10661) (by rfl) n10661
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[-1,0,0,-1]] (target:=M10694) (by rfl) n10694
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,1],[-1,0,0,0]] (target:=M3511) (by rfl) n3511
  · exact castRows u v required _ [[1,0,1,0],[1,-1,2,0],[0,0,0,1],[-1,1,-1,0]] (target:=M10723) (by rfl) n10723
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[-1,0,1,-1]] (target:=M10764) (by rfl) n10764
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,1],[-1,0,1,0]] (target:=M10694) (by rfl) n10694
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1] (by decide +kernel) (by rfl)
def M10970 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n10970 : R M10970 G := by
  exact symmetry u v required M10970 M6648 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0],[0,1,0,-1],[0,0,1,-2],[0,0,0,-1]] (by rfl) n6648
def M11189 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0)]
theorem n11189 : R M11189 G := by
  exact symmetry u v required M11189 M2497 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] (by rfl) n2497
def M11319 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-4,2,0),(0,0,0,1,0,-4,0,2)]
theorem n11319 : R M11319 G := by
  apply branch u v required M11319 false P56
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,1,1,0],[0,0,0,0,1],[-1,0,-1,0,0]] (target:=M11277) (by rfl) n11277
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-2,2,-2,1,0],[-2,2,-2,0,1],[-1,1,-1,0,0]] (target:=M11304) (by rfl) n11304
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,1,-1],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M11306) (by rfl) n11306
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,2,-1,0],[-2,0,2,-1,0],[-2,0,2,-2,1],[-1,0,1,-1,0]] (target:=M11318) (by rfl) n11318
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,0,0,1],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M11277) (by rfl) n11277
def M11329 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,0,0,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,0,2,0,0)]
theorem n11329 : R M11329 G := by
  exact symmetry u v required M11329 M2497 P24 (move P24) (u (P24 0)) (v (P24 0)) (moved_u _) (moved_v _) pr24 [[-1,0,0,1],[0,1,0,1],[0,0,1,0],[0,0,0,-1]] (by rfl) n2497
#print axioms n799
end Sun34.PaperC.Five
