import CGenF5Level7
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M72 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,0,-2),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n72 : R M72 G := by
  exact symmetry u v required M72 M71 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,1],[0,1,0,0,-1],[0,0,1,0,-1],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n71
def M583 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n583 : R M583 G := by
  exact symmetry u v required M583 M582 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,1],[0,1,0,2],[0,0,1,-1],[0,0,0,-1]] (by rfl) n582
def M795 : List V := [(1,0,0,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n795 : R M795 G := by
  apply branch u v required M795 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[1,0,1,0,0],[1,0,1,-1,1],[1,0,1,-1,0]] (target:=M649) (by rfl) n649
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M793) (by rfl) n793
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M794) (by rfl) n794
def M963 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n963 : R M963 G := by
  apply branch u v required M963 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M860) (by rfl) n860
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,0],[-1,1,-1,0,-1]] (target:=M880) (by rfl) n880
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M912) (by rfl) n912
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,0,1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M942) (by rfl) n942
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M961) (by rfl) n961
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M1207 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1207 : R M1207 G := by
  apply branch u v required M1207 false P18
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1131) (by rfl) n1131
  · exact castRows u v required _ [[1,0,1,0,0],[1,-1,2,0,0],[0,0,0,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M1132) (by rfl) n1132
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,-1],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1177) (by rfl) n1177
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,-1,0]] (target:=M1206) (by rfl) n1206
def M1374 : List V := [(1,0,0,0,0,2,0,0),(0,1,-1,0,0,2,-2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1374 : R M1374 G := by
  apply branch u v required M1374 false P16
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,-1],[-1,1,0,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1325) (by rfl) n1325
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M1341) (by rfl) n1341
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M1341) (by rfl) n1341
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[1,0,-1,1,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1373) (by rfl) n1373
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M1472 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,-2,2,2),(0,0,0,1,0,0,0,2),(0,0,0,0,2,-2,0,0)]
theorem n1472 : R M1472 G := by
  apply branch u v required M1472 false P24
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[1,1,1,0,-1],[0,0,0,1,0],[1,1,0,0,0],[1,1,0,0,-1]] (target:=M1405) (by rfl) n1405
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1436) (by rfl) n1436
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,0,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M1470) (by rfl) n1470
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-2,0] (by decide +kernel) (by rfl)
def M1588 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n1588 : R M1588 G := by
  exact symmetry u v required M1588 M582 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n582
def M1658 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,6,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1658 : R M1658 G := by
  apply branch u v required M1658 false P40
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,1,0],[1,0,0,1,-1]] (target:=M1614) (by rfl) n1614
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M1637) (by rfl) n1637
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M1657) (by rfl) n1657
def M1722 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,8,-2,-2),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1722 : R M1722 G := by
  apply branch u v required M1722 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,0,1,0,0],[1,0,0,1,0,-1]] (target:=M1714) (by rfl) n1714
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[1,-1,0,1,0,1],[1,-1,0,1,0,0]] (target:=M1719) (by rfl) n1719
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M1883 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,0,2,-2,0,0)]
theorem n1883 : R M1883 G := by
  apply branch u v required M1883 false P37
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,1,0,0],[1,0,1,0,-1]] (target:=M1846) (by rfl) n1846
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[-1,1,-1,1,0],[1,-1,1,0,1],[1,-1,1,0,0]] (target:=M1865) (by rfl) n1865
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M1881) (by rfl) n1881
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M1953 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,-2,0,0)]
theorem n1953 : R M1953 G := by
  apply branch u v required M1953 false P39
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[1,0,0,1,0],[1,0,0,1,-1]] (target:=M1908) (by rfl) n1908
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,2,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,-1,0],[-1,1,0,0,0],[1,-1,0,1,1],[1,-1,0,1,0]] (target:=M1928) (by rfl) n1928
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M1951) (by rfl) n1951
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M2123 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2123 : R M2123 G := by
  apply branch u v required M2123 false P16
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[1,0,1,0,1],[1,0,1,0,0]] (target:=M2076) (by rfl) n2076
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,-1],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2104) (by rfl) n2104
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M2121) (by rfl) n2121
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
def M2125 : List V := [(1,0,0,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,0,-2)]
theorem n2125 : R M2125 G := by
  exact symmetry u v required M2125 M582 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,1],[0,1,0,2],[0,0,1,-1],[0,0,0,-1]] (by rfl) n582
def M2194 : List V := [(1,0,0,0,0,2,0,0),(0,1,-1,0,0,2,0,-2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2194 : R M2194 G := by
  apply branch u v required M2194 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2128) (by rfl) n2128
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[0,0,0,0,1]] (target:=M2169) (by rfl) n2169
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[1,-1,0,2,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M2192) (by rfl) n2192
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
def M2292 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,-2,6),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n2292 : R M2292 G := by
  apply branch u v required M2292 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[1,0,1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M2277) (by rfl) n2277
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,1],[-1,1,-1,0,0,0]] (target:=M2290) (by rfl) n2290
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,-2,1,-1] (by decide +kernel) (by rfl)
def M2351 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,2,2,-2),(0,0,0,0,2,-2,0,0)]
theorem n2351 : R M2351 G := by
  apply branch u v required M2351 false P18
  apply ten
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[1,-1,0,2,0],[-1,1,0,-1,1],[-1,1,0,-1,0]] (target:=M2320) (by rfl) n2320
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,1,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M2350) (by rfl) n2350
def M2421 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2421 : R M2421 G := by
  apply branch u v required M2421 false P36
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M2408) (by rfl) n2408
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2418) (by rfl) n2418
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-1,0,0] (by decide +kernel) (by rfl)
def M2476 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-2,0,0),(0,0,1,0,0,-4,2,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0)]
theorem n2476 : R M2476 G := by
  apply branch u v required M2476 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,-1,0,1,0,-1],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,1,0,0,0,1]] (target:=M2460) (by rfl) n2460
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,2,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,1,-1,0,0],[-1,0,0,0,0,0],[-1,0,0,-1,1,0],[-1,0,0,-1,0,1],[-1,0,0,-1,0,0]] (target:=M2472) (by rfl) n2472
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,0] (by decide +kernel) (by rfl)
def M2550 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,-1,0,-2,2,0),(0,0,0,0,2,-2,0,0)]
theorem n2550 : R M2550 G := by
  apply branch u v required M2550 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,1],[-1,0,-1,1,1],[-1,0,-1,0,1],[0,0,0,0,1]] (target:=M2526) (by rfl) n2526
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[-1,0,1,0,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M2548) (by rfl) n2548
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,1,0] (by decide +kernel) (by rfl)
def M2596 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2596 : R M2596 G := by
  apply branch u v required M2596 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,3,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[-1,0,1,1,-1,1],[0,0,0,0,1,0],[1,0,-1,0,1,0],[1,0,-1,0,1,-1]] (target:=M2588) (by rfl) n2588
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,-1,1,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,0,1,-1,0]] (target:=M2595) (by rfl) n2595
def M2630 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,4,-2),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2630 : R M2630 G := by
  exact symmetry u v required M2630 M2320 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,1],[0,0,1,0,1],[0,1,0,0,2],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n2320
def M2698 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-2)]
theorem n2698 : R M2698 G := by
  apply branch u v required M2698 false P38
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[1,0,1,0,0,0],[1,0,1,0,-1,0],[0,0,0,0,0,1]] (target:=M2688) (by rfl) n2688
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,-1,-1,2,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2696) (by rfl) n2696
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M2741 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,-4,2,0),(0,0,1,0,0,-2,0,0),(0,0,0,1,0,-4,0,2),(0,0,0,0,2,-2,0,0)]
theorem n2741 : R M2741 G := by
  apply branch u v required M2741 false P80
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,-1,1,0,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,1,0,0,0,1]] (target:=M2726) (by rfl) n2726
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[-1,0,-1,1,0,0],[-1,0,-1,0,1,0],[-1,0,-1,0,0,1],[-1,0,-1,0,0,0]] (target:=M2737) (by rfl) n2737
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,-1,0] (by decide +kernel) (by rfl)
def M2815 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,-1,0,-2,2,0),(0,0,1,-1,0,2,0,-2),(0,0,0,0,2,-2,0,0)]
theorem n2815 : R M2815 G := by
  apply branch u v required M2815 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,1,-1,1],[-1,0,0,0,1],[-1,0,0,-1,1],[0,0,0,0,1]] (target:=M2796) (by rfl) n2796
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[1,0,-1,1,0]] (target:=M2813) (by rfl) n2813
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,1,0] (by decide +kernel) (by rfl)
def M2986 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,0,2),(0,0,0,0,0,0,2,-2)]
theorem n2986 : R M2986 G := by
  apply branch u v required M2986 false P16
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,-1,1],[0,0,0,0,1]] (target:=M2854) (by rfl) n2854
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,1],[0,0,0,0,1]] (target:=M2902) (by rfl) n2902
  · exact castRows u v required _ [[1,1,-1,1,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,0],[0,0,0,0,1]] (target:=M2941) (by rfl) n2941
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M2967) (by rfl) n2967
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,0,1,0],[0,0,0,0,1]] (target:=M2985) (by rfl) n2985
def M3139 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n3139 : R M3139 G := by
  exact symmetry u v required M3139 M912 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,1,0,0,1],[0,0,1,0,0],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n912
def M3352 : List V := [(1,0,0,0,0,2,-2,2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,2,-2)]
theorem n3352 : R M3352 G := by
  apply branch u v required M3352 false P9
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,-1,0,0],[-1,1,0,0,0],[0,0,0,1,0],[1,-1,1,0,1],[1,-1,1,0,0]] (target:=M3287) (by rfl) n3287
  · exact castRows u v required _ [[1,0,0,1,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,-1,0,1,0]] (target:=M3288) (by rfl) n3288
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,-1],[0,0,0,0,1]] (target:=M3318) (by rfl) n3318
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,-1],[0,0,0,0,1]] (target:=M3350) (by rfl) n3350
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,1] (by decide +kernel) (by rfl)
def M3420 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,2,2,0)]
theorem n3420 : R M3420 G := by
  apply branch u v required M3420 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M3353) (by rfl) n3353
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M3375) (by rfl) n3375
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,1,0,0,0],[-1,1,0,0,-1]] (target:=M3384) (by rfl) n3384
  · exact castRows u v required _ [[1,1,-1,1,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M3417) (by rfl) n3417
  · exact castRows u v required _ [[1,1,-1,0,1],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[-1,0,1,0,-1]] (target:=M3418) (by rfl) n3418
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
def M3435 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,-4,2,0)]
theorem n3435 : R M3435 G := by
  apply branch u v required M3435 false P13
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,2,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M3429) (by rfl) n3429
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,0,-1,1],[-1,1,0,0,-1,0]] (target:=M3433) (by rfl) n3433
  · exact castRows u v required _ [[-2,1,2,-2,0,2],[-1,0,2,-1,0,1],[0,0,0,1,0,0],[0,0,0,0,1,0],[2,0,-2,2,0,-1],[1,0,-1,1,0,-1]] (target:=M3434) (by rfl) n3434
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0] (by decide +kernel) (by rfl)
def M3445 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,4,-2,-4,2)]
theorem n3445 : R M3445 G := by
  apply branch u v required M3445 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[1,0,1,0,0,1],[1,0,1,0,0,0]] (target:=M3438) (by rfl) n3438
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,1,0,-1,0,0],[-2,2,0,-2,0,-1]] (target:=M3442) (by rfl) n3442
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,1],[-1,0,1,-1,0,0]] (target:=M3444) (by rfl) n3444
  · exact castRows u v required _ [[-1,1,1,0,-1,-1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,0,-1,0],[-2,0,2,0,-2,-1]] (target:=M3442) (by rfl) n3442
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
def M3461 : List V := [(1,0,0,0,0,-2,6,-2),(0,1,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,-6,2)]
theorem n3461 : R M3461 G := by
  apply branch u v required M3461 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0],[-1,0,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,-1,0,0,1],[1,0,1,0,0,0]] (target:=M3449) (by rfl) n3449
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M3454) (by rfl) n3454
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[-1,0,1,-1,0,0]] (target:=M3460) (by rfl) n3460
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,1,1,-2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,1],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,0,0,-1,1,1]] (target:=M3454) (by rfl) n3454
def M3482 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-2,-2)]
theorem n3482 : R M3482 G := by
  apply branch u v required M3482 false P23
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,2,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1],[1,-1,1,0,0,0]] (target:=M3474) (by rfl) n3474
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,-1],[-1,0,2,-1,0,-1],[0,0,0,1,0,0],[0,0,0,0,1,0],[-1,0,1,-1,0,0],[-2,0,2,-2,0,-1]] (target:=M3481) (by rfl) n3481
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1,-1] (by decide +kernel) (by rfl)
def M3512 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,-2,0,0)]
theorem n3512 : R M3512 G := by
  exact symmetry u v required M3512 M1101 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n1101
def M3620 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2)]
theorem n3620 : R M3620 G := by
  apply branch u v required M3620 false P78
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,1],[1,0,1,0,0]] (target:=M3540) (by rfl) n3540
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,1,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,-1,0]] (target:=M3563) (by rfl) n3563
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,1,0],[1,0,0,1,0],[0,0,0,1,0],[1,0,-1,1,1],[-1,0,1,-1,0]] (target:=M3596) (by rfl) n3596
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M3618) (by rfl) n3618
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,1,0,-1] (by decide +kernel) (by rfl)
def M3914 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,-2,0,0)]
theorem n3914 : R M3914 G := by
  exact symmetry u v required M3914 M1131 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0],[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1]] (by rfl) n1131
def M3982 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,2,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,-2,2,2)]
theorem n3982 : R M3982 G := by
  apply branch u v required M3982 false P17
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M3948) (by rfl) n3948
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M3980) (by rfl) n3980
  · exact castRows u v required _ [[1,1,0,-1,1],[1,0,1,-1,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,0,1,-1]] (target:=M3981) (by rfl) n3981
def M3984 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,2,0),(0,0,0,0,2,2,-4,0),(0,0,0,0,0,4,-4,0)]
theorem n3984 : R M3984 G := by
  exact symmetry u v required M3984 M1297 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n1297
def M3986 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2),(0,0,0,0,4,0,-4,0)]
theorem n3986 : R M3986 G := by
  exact symmetry u v required M3986 M3135 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]] (by rfl) n3135
def M4612 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,0,2)]
theorem n4612 : R M4612 G := by
  apply branch u v required M4612 false P10
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,-1,1,0,1],[1,-1,0,1,1],[0,0,0,0,1],[-1,1,0,0,-1]] (target:=M4557) (by rfl) n4557
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[1,0,-1,0,1]] (target:=M4586) (by rfl) n4586
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,1,-1,1],[0,0,0,1,0],[0,0,0,0,1],[1,0,0,-1,1]] (target:=M4611) (by rfl) n4611
def M4718 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,0,0,2,-2,0)]
theorem n4718 : R M4718 G := by
  apply branch u v required M4718 false P10
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,-2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0],[-1,0,0,0,0],[0,0,0,1,0],[-1,0,-1,0,0],[0,0,0,0,1]] (target:=M4650) (by rfl) n4650
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,1],[0,0,0,1,0],[-1,1,-1,0,1],[0,0,0,0,1]] (target:=M4678) (by rfl) n4678
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[2,0,-1,2,0],[1,0,-1,2,0],[-1,0,1,-1,1],[-1,0,1,-1,0]] (target:=M4697) (by rfl) n4697
  · exact castRows u v required _ [[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[-1,0,1,0,0],[0,0,0,0,1]] (target:=M4716) (by rfl) n4716
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
def M4811 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,0,4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2),(0,0,0,0,0,2,-2,0)]
theorem n4811 : R M4811 G := by
  apply branch u v required M4811 false P7
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,0,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,1],[0,0,0,1,0,0],[-1,1,-1,0,1,1],[-1,1,-1,0,0,1],[0,0,0,0,0,1]] (target:=M4796) (by rfl) n4796
  · exact castRows u v required _ [[1,0,0,1,0,-1],[-1,1,1,-1,0,1],[0,0,0,1,0,0],[-1,1,0,-1,1,1],[-1,1,0,-1,0,1],[0,0,0,0,0,1]] (target:=M4802) (by rfl) n4802
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,0,-1,0],[1,0,0,0,1,0],[0,0,0,1,0,0],[1,0,-1,0,2,0],[1,0,-1,0,1,0],[0,0,0,0,0,1]] (target:=M4802) (by rfl) n4802
  · exact castRows u v required _ [[1,1,0,-1,1,0],[-1,0,1,1,-1,0],[0,0,0,1,0,0],[-1,0,0,1,0,0],[-1,0,0,1,-1,0],[0,0,0,0,0,1]] (target:=M4810) (by rfl) n4810
def M4923 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,-2,0,2,2)]
theorem n4923 : R M4923 G := by
  apply branch u v required M4923 false P30
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0],[1,1,1,0,0],[0,0,0,1,0],[1,1,0,0,1],[1,1,0,0,0]] (target:=M4867) (by rfl) n4867
  · exact castRows u v required _ [[0,1,0,0,0],[-1,0,0,0,0],[0,0,0,1,0],[0,0,0,0,1],[1,0,1,0,0]] (target:=M4880) (by rfl) n4880
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[-1,1,0,0,0],[0,0,0,1,0],[-1,1,-1,0,1],[-1,1,-1,0,0]] (target:=M4905) (by rfl) n4905
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0],[1,0,0,0,1],[0,0,0,1,0],[0,0,0,0,1],[-1,0,1,0,-1]] (target:=M4922) (by rfl) n4922
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-2,1] (by decide +kernel) (by rfl)
def M4965 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,-2,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,-4,0,6),(0,0,0,0,4,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n4965 : R M4965 G := by
  apply branch u v required M4965 false P8
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,2,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,0],[-2,0,1,2,-2,1,0],[0,0,0,1,0,0,0],[-2,0,0,2,-1,1,0],[-1,0,0,1,-1,1,0],[-2,0,0,2,-2,1,0],[0,0,0,0,0,0,1]] (target:=M4964) (by rfl) n4964
def M4988 : List V := [(1,0,0,0,0,4,-2,0),(0,1,0,0,0,6,-4,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,-4,2),(0,0,0,0,2,6,-8,0),(0,0,0,0,0,10,-10,0)]
theorem n4988 : R M4988 G := by
  apply branch u v required M4988 false P13
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,0,-2,0,0],[-3,0,1,0,-3,0,0],[0,0,0,1,0,0,0],[-2,0,0,0,-1,0,0],[-3,0,0,0,-3,1,0],[-4,0,0,0,-4,0,1],[-5,0,0,0,-5,0,1]] (target:=M4983) (by rfl) n4983
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[2,1,-2,2,0,-2,2],[3,0,-2,3,0,-3,3],[0,0,0,1,0,0,0],[2,0,-2,2,1,-2,2],[3,0,-3,3,0,-2,3],[4,0,-4,4,0,-4,5],[5,0,-5,5,0,-5,6]] (target:=M4983) (by rfl) n4983
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,-1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,1,0,2,-2,0,0],[-3,0,1,3,-3,0,0],[0,0,0,1,0,0,0],[-2,0,0,2,-1,0,0],[-3,0,0,3,-3,1,0],[-4,0,0,4,-4,0,1],[-5,0,0,5,-5,0,1]] (target:=M4987) (by rfl) n4987
def M4990 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,0,-2,0),(0,0,1,0,0,0,2,0),(0,0,0,1,4,0,-4,2),(0,0,0,0,0,2,-2,0)]
theorem n4990 : R M4990 G := by
  exact symmetry u v required M4990 M4961 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0,0,0],[0,0,0,1,-2],[0,0,1,0,1],[0,1,0,0,-1],[0,0,0,0,-1]] (by rfl) n4961
def M5036 : List V := [(1,0,0,0,0,0,0,2),(0,1,0,-1,0,0,-2,2),(0,0,1,0,0,0,2,0),(0,0,0,0,2,0,0,-2),(0,0,0,0,0,2,2,-4)]
theorem n5036 : R M5036 G := by
  exact symmetry u v required M5036 M1341 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0,0,0],[0,-1,0,0,-1],[0,0,1,0,0],[0,0,0,1,-1],[0,0,0,0,-1]] (by rfl) n1341
def M5065 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,0,2,-2),(0,0,1,0,0,0,2,0),(0,0,0,1,2,-2,2,0)]
theorem n5065 : R M5065 G := by
  apply branch u v required M5065 false P9
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [-1,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1,0],[1,-1,1,1,0],[0,0,0,1,0],[1,-1,0,1,1],[-1,1,0,-1,0]] (target:=M5046) (by rfl) n5046
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,-1,0,1],[1,0,0,0,1],[0,0,0,1,0],[1,0,-1,0,2],[-1,0,1,0,-1]] (target:=M5064) (by rfl) n5064
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1,0] (by decide +kernel) (by rfl)
#print axioms n72
end Sun34.PaperC.Five
