import CGenF5Level4
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M1829 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,0),(0,0,1,0,0,4,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n1829 : R M1829 G := by
  exact symmetry u v required M1829 M739 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,-1,1,0,1],[-1,0,1,-3,2,0,3],[-1,1,0,-2,1,0,2],[0,0,0,-4,3,0,3],[0,0,0,-4,3,1,3],[0,0,0,-4,3,0,4],[0,0,0,-1,1,0,0]] (by rfl) n739
def M1832 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-2),(0,0,1,0,0,4,0,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-2),(0,0,0,0,0,8,0,-2),(0,0,0,0,0,0,2,0)]
theorem n1832 : R M1832 G := by
  apply branch u v required M1832 false P102
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[3,1,0,3,0,0,-1,0],[1,0,1,1,0,0,-1,0],[2,0,0,3,0,0,-1,0],[2,0,0,2,1,0,-1,0],[1,0,0,1,0,1,-1,0],[1,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,1],[4,0,0,4,0,0,-1,0]] (target:=M1831) (by rfl) n1831
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
def M1840 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n1840 : R M1840 G := by
  apply branch u v required M1840 false P26
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,0,-2,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,1,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,-1,0],[0,0,1,0,0,0,0,0],[1,0,0,0,1,0,-1,0],[1,0,0,-1,2,0,-1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[1,0,0,-1,1,0,-1,1],[-1,0,0,1,-1,0,1,0]] (target:=M1839) (by rfl) n1839
def M1865 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,0),(0,0,1,0,0,0,-2,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1865 : R M1865 G := by
  apply branch u v required M1865 false P18
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,0,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1857) (by rfl) n1857
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[-1,1,0,0,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1862) (by rfl) n1862
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,-1] (by decide +kernel) (by rfl)
def M1873 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,8,0,-4),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1873 : R M1873 G := by
  apply branch u v required M1873 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,2,1,0,0,2,-2,-2],[1,1,0,1,0,1,-1,-1],[2,2,0,0,1,2,-2,-2],[3,3,0,0,0,4,-3,-3],[3,3,0,0,0,3,-2,-3],[1,1,0,0,0,1,-1,0],[1,1,0,0,0,1,-1,-1]] (target:=M1871) (by rfl) n1871
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,-3,0,0,3,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,-3,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,2,0] (by decide +kernel) (by rfl)
def M1879 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,-2,-2),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,0,2,0),(0,0,0,0,2,6,-4,-2),(0,0,0,0,0,8,-4,-2)]
theorem n1879 : R M1879 G := by
  apply branch u v required M1879 false P22
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,-1,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,1,-1,0,-1,1],[-1,1,0,0,0,-1,1],[1,-1,0,1,1,1,-1],[-2,2,0,-2,0,-1,2],[-2,2,0,-2,0,-2,3],[-1,1,0,-1,0,-1,1]] (target:=M1877) (by rfl) n1877
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
def M1893 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,4,0,0),(0,0,0,1,0,6,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n1893 : R M1893 G := by
  exact symmetry u v required M1893 M325 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,-1,1,1,0],[-1,0,1,-2,1,2,0],[-1,1,0,-3,2,3,0],[0,0,0,-4,3,3,0],[0,0,0,-4,3,3,1],[0,0,0,-4,3,4,0],[0,0,0,-1,1,0,0]] (by rfl) n325
def M1900 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,6,2),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2)]
theorem n1900 : R M1900 G := by
  apply branch u v required M1900 false P28
  apply ten
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,1,-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-2,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1,0,0,-1,0],[-1,0,2,-1,0,0,-1,0],[-1,0,1,0,0,0,-1,0],[0,0,0,0,1,0,0,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,1,-1,0,0,-1,1],[1,0,-1,1,0,0,1,0]] (target:=M1899) (by rfl) n1899
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
def M1928 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,0,-2,2),(0,0,0,1,0,2,-2,0),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n1928 : R M1928 G := by
  apply branch u v required M1928 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,0,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1917) (by rfl) n1917
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M1925) (by rfl) n1925
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,1,0] (by decide +kernel) (by rfl)
def M1933 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,0,-4),(0,0,1,0,0,4,0,-2),(0,0,0,1,0,6,0,-4),(0,0,0,0,2,8,0,-6),(0,0,0,0,0,10,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n1933 : R M1933 G := by
  apply branch u v required M1933 false P83
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,2,1,0,0,2,-2,-2],[1,1,0,1,0,1,-1,-1],[2,2,0,0,1,2,-2,-2],[3,3,0,0,0,4,-3,-3],[3,3,0,0,0,3,-2,-3],[1,1,0,0,0,1,-1,0],[1,1,0,0,0,1,-1,-1]] (target:=M1931) (by rfl) n1931
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,0,0,-2,0,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,2,0,0,-3,3,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,-3,3,0,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,-3,3,0,-1,0] (by decide +kernel) (by rfl)
def M1948 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-2,-2),(0,0,0,0,2,6,-4,-2),(0,0,0,0,0,8,-4,-2)]
theorem n1948 : R M1948 G := by
  apply branch u v required M1948 false P18
  apply ten
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,1,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[1,-1,1,1,0,0,0],[-1,1,0,0,0,0,0],[-1,1,0,-1,1,0,0],[-2,2,0,-2,0,1,0],[-2,2,0,-2,0,0,1],[-1,1,0,-1,0,0,0]] (target:=M1947) (by rfl) n1947
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
def M1990 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n1990 : R M1990 G := by
  apply branch u v required M1990 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,1,0,1,-1,0],[1,0,1,0,0,0,0],[1,0,1,0,0,-1,1],[2,0,2,0,0,-2,1]] (target:=M1983) (by rfl) n1983
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,-2,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[-1,0,1,-1,1,0,0],[-1,0,1,-1,0,1,0],[-1,0,1,-1,0,0,1],[-1,0,1,-1,0,0,0]] (target:=M1988) (by rfl) n1988
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M2002 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2002 : R M2002 G := by
  apply branch u v required M2002 false P100
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[1,1,1,0,0,0,0],[0,0,0,1,0,0,0],[-2,-2,0,0,1,0,0],[1,1,0,0,0,1,0],[1,1,0,0,0,0,1],[-1,-1,0,0,0,0,0]] (target:=M1997) (by rfl) n1997
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,0,-1,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,-1] (by decide +kernel) (by rfl)
def M2028 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,0),(0,0,0,0,0,4,-2,0)]
theorem n2028 : R M2028 G := by
  apply branch u v required M2028 false P45
  apply ten
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [2,0,-1,2,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,-1],[0,0,0,1,0,0,0],[-1,1,-1,0,1,0,-1],[-1,1,-1,0,0,1,-1],[-1,1,-1,0,0,0,0],[-1,1,-1,0,0,0,-1]] (target:=M2025) (by rfl) n2025
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-2,0,1,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M2048 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,-2,4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2048 : R M2048 G := by
  apply branch u v required M2048 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0],[-2,0,-1,0,0,2,-1],[0,0,0,1,0,0,0],[-1,0,-1,0,1,1,-1],[-1,0,-1,0,0,2,-1],[-1,0,-1,0,0,1,0],[-2,0,-2,0,0,2,-1]] (target:=M2044) (by rfl) n2044
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,1,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,-1,0,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,-1,3,-3,0,1] (by decide +kernel) (by rfl)
def M2075 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2075 : R M2075 G := by
  apply branch u v required M2075 false P33
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,-1],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,0,1,1,-1,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[2,0,0,2,0,-2,1]] (target:=M2071) (by rfl) n2071
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[1,0,-1,1,1,0,0],[1,0,-1,1,0,1,0],[1,0,-1,1,0,0,1],[1,0,-1,1,0,0,0]] (target:=M2074) (by rfl) n2074
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M2091 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,10,-8),(0,0,0,1,0,0,2,0),(0,0,0,0,2,0,-4,2),(0,0,0,0,0,2,-4,2)]
theorem n2091 : R M2091 G := by
  apply branch u v required M2091 false P19
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,2,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,0,1,0,1],[0,0,0,0,1,0,0],[-1,0,0,1,-1,1,-1],[-1,0,0,1,-1,0,0],[-1,0,0,1,-1,0,-1]] (target:=M2090) (by rfl) n2090
def M2100 : List V := [(1,0,0,0,0,0,8,-10),(0,1,0,0,0,0,4,-6),(0,0,1,0,0,0,2,-4),(0,0,0,1,0,0,6,-8),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-14)]
theorem n2100 : R M2100 G := by
  apply branch u v required M2100 false P114
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-2,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,2,0,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,-2,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-5,1,5,-5,0,-5,0,0],[-3,0,4,-3,0,-3,0,0],[-2,0,2,-1,0,-2,0,0],[-4,0,4,-4,1,-4,0,0],[-2,0,2,-2,0,-1,0,0],[-2,0,2,-2,0,-2,1,0],[-7,0,7,-7,0,-7,0,1],[-1,0,1,-1,0,-1,0,0]] (target:=M2099) (by rfl) n2099
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,0,-3,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,1,-1,0] (by decide +kernel) (by rfl)
def M2156 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,0),(0,0,1,0,0,2,0,2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,-2,0,0),(0,0,0,0,0,0,2,-4)]
theorem n2156 : R M2156 G := by
  apply branch u v required M2156 false P92
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,-1,1],[-2,0,-1,0,0,-2,2],[-1,0,-1,1,0,-1,1],[-1,0,-1,0,1,-1,1],[1,0,1,0,0,2,-1],[1,0,1,0,0,1,-1],[0,0,0,0,0,0,1]] (target:=M2147) (by rfl) n2147
  · exact castRows u v required _ [[-1,1,0,-1,0,0,1],[-2,0,1,-2,0,0,2],[-1,0,0,0,0,0,1],[-1,0,0,-1,1,0,1],[1,0,0,1,0,1,-1],[1,0,0,1,0,0,-1],[0,0,0,0,0,0,1]] (target:=M2152) (by rfl) n2152
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,-1,1,0,0],[2,0,1,-2,2,0,0],[1,0,0,0,1,0,0],[1,0,0,-1,2,0,0],[-1,0,0,1,-1,1,0],[-1,0,0,1,-1,0,0],[0,0,0,0,0,0,1]] (target:=M2147) (by rfl) n2147
def M2183 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,-4,6),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2183 : R M2183 G := by
  apply branch u v required M2183 false P97
  apply ten
  · exact castRows u v required _ [[-1,0,0,0,0,0,0],[0,0,1,0,0,0,0],[1,1,0,1,0,0,0],[-2,-2,0,0,1,0,0],[1,1,0,0,0,1,0],[1,1,0,0,0,0,1],[-1,-1,0,0,0,0,0]] (target:=M2178) (by rfl) n2178
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,1,-1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,1,-1,0,-1] (by decide +kernel) (by rfl)
def M2186 : List V := [(1,0,0,0,0,0,8,-10),(0,1,0,0,0,0,2,-4),(0,0,1,0,0,0,4,-6),(0,0,0,1,0,0,6,-8),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4),(0,0,0,0,0,0,10,-14)]
theorem n2186 : R M2186 G := by
  apply branch u v required M2186 false P116
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,2,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,-3,0,0,-3,0,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,0,-2,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,-2,2,0,0,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,4,-1,0,-3,0,-3,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[5,1,-5,5,0,-5,0,0],[2,0,-1,2,0,-2,0,0],[3,0,-3,4,0,-3,0,0],[4,0,-4,4,1,-4,0,0],[2,0,-2,2,0,-1,0,0],[2,0,-2,2,0,-2,1,0],[7,0,-7,7,0,-7,0,1],[1,0,-1,1,0,-1,0,0]] (target:=M1839) (by rfl) n1839
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,1,-1,-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,3,-3,0,-3,2] (by decide +kernel) (by rfl)
def M2221 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,0,0,2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2221 : R M2221 G := by
  apply branch u v required M2221 false P18
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,-1,2,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,-1,0],[0,0,1,0,0,0],[0,0,0,1,0,0],[0,0,0,0,1,0],[0,0,0,0,0,1]] (target:=M2202) (by rfl) n2202
  · exact castRows u v required _ [[0,1,0,0,0,0],[-1,1,0,0,0,-1],[0,0,0,1,0,0],[-1,1,-1,0,1,-1],[-1,1,-1,0,0,0],[-1,1,-1,0,0,-1]] (target:=M2219) (by rfl) n2219
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,1,-2,0,2] (by decide +kernel) (by rfl)
def M2243 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,-2,4),(0,0,0,1,0,2,-2,2),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2243 : R M2243 G := by
  apply branch u v required M2243 false P32
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,1,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,-1,0],[0,0,1,0,0,0,0],[-2,0,0,-1,0,2,-1],[-1,0,0,-1,1,1,-1],[-1,0,0,-1,0,2,-1],[-1,0,0,-1,0,1,0],[-2,0,0,-2,0,2,-1]] (target:=M2241) (by rfl) n2241
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,0,1,-2,0,1] (by decide +kernel) (by rfl)
def M2268 : List V := [(1,0,0,0,0,0,6,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,8,2),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,4,2),(0,0,0,0,0,2,4,2),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n2268 : R M2268 G := by
  apply branch u v required M2268 false P25
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,-1,-1,0,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,3,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [39,-1,0,39,0,-39,0,-15,27] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[1,-1,1,1,0,0,1,0,-1],[1,-1,1,0,1,0,1,0,-1],[1,-1,1,0,0,1,1,0,-1],[1,-1,1,0,0,0,2,0,-1],[1,-1,1,0,0,0,1,1,-1],[-1,1,-1,0,0,0,-1,0,1]] (target:=M2267) (by rfl) n2267
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [51,-52,0,0,51,0,0,21,-36] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,2,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-4,1,3,0,-4,0,4,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-1,-4,4,0,0,2,-3] (by decide +kernel) (by rfl)
def M2313 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,8,-4),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,6,-2),(0,0,0,0,2,0,8,-4),(0,0,0,0,0,2,8,-4),(0,0,0,0,0,0,10,-4)]
theorem n2313 : R M2313 G := by
  exact symmetry u v required M2313 M577 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0,0,0,1,-1],[0,0,1,0,0,2,-2],[0,1,0,0,0,4,-4],[0,0,0,1,0,3,-3],[0,0,0,0,1,4,-4],[0,0,0,0,0,4,-3],[0,0,0,0,0,5,-4]] (by rfl) n577
def M2344 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,4,-4),(0,0,1,0,0,2,2,-2),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2344 : R M2344 G := by
  apply branch u v required M2344 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,0,-1],[-1,0,0,0,0,0,0],[-1,0,-1,1,0,0,0],[-2,0,-2,0,1,0,1],[1,0,1,0,0,1,-1],[1,0,1,0,0,0,0],[2,0,2,0,0,0,-1]] (target:=M2340) (by rfl) n2340
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-2,0,3,0,-2,0,-2],[-1,0,1,1,-1,0,-1],[-2,0,2,0,-1,0,-2],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,-1,0,1,0,1]] (target:=M2343) (by rfl) n2343
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,2] (by decide +kernel) (by rfl)
def M2382 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,6,-4),(0,0,0,0,0,2,6,-4),(0,0,0,0,0,0,8,-4)]
theorem n2382 : R M2382 G := by
  apply branch u v required M2382 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,-1,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,-1,-2,2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[2,0,-1,2,0,-2,2],[1,0,-1,2,0,-1,1],[2,0,-2,2,1,-2,2],[2,0,-2,2,0,-1,2],[2,0,-2,2,0,-2,3],[1,0,-1,1,0,-1,1]] (target:=M739) (by rfl) n739
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[1,0,0,1,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]] (target:=M2381) (by rfl) n2381
def M2394 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,0,6,-4),(0,0,1,0,0,0,8,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,0,-2,0),(0,0,0,0,0,2,-2,0)]
theorem n2394 : R M2394 G := by
  apply branch u v required M2394 false P31
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,1,0,0,0],[1,0,0,1,0,-1,1],[1,0,0,1,0,-1,0]] (target:=M2389) (by rfl) n2389
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [2,0,0,-1,2,-2,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,1,0,0,0,0,1],[0,0,0,0,1,0,0],[1,-1,0,1,0,1,-1],[1,-1,0,1,0,0,0],[1,-1,0,1,0,0,-1]] (target:=M2393) (by rfl) n2393
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,-1,0,2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-2,0,2,-1,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M2399 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n2399 : R M2399 G := by
  exact symmetry u v required M2399 M739 P29 (move P29) (u (P29 0)) (v (P29 0)) (moved_u _) (moved_v _) pr29 [[-1,0,0,-1,1,1,0],[-1,0,1,-3,2,3,0],[-1,1,0,-2,1,2,0],[0,0,0,-4,3,3,0],[0,0,0,-4,3,3,1],[0,0,0,-4,3,4,0],[0,0,0,-1,1,0,0]] (by rfl) n739
def M2415 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,6,0,-4),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-6),(0,0,0,0,0,8,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2415 : R M2415 G := by
  exact symmetry u v required M2415 M1877 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,-2],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,1],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1877
def M2430 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n2430 : R M2430 G := by
  apply branch u v required M2430 false P47
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,0,-1,1,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[1,0,0,0,1,-1,0]] (target:=M2428) (by rfl) n2428
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-3,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
def M2445 : List V := [(1,0,0,0,0,0,6,-6),(0,1,0,0,0,0,8,-10),(0,0,1,0,0,0,4,-4),(0,0,0,1,0,0,2,-2),(0,0,0,0,2,0,4,-6),(0,0,0,0,0,2,4,-6),(0,0,0,0,0,0,10,-12)]
theorem n2445 : R M2445 G := by
  apply branch u v required M2445 false P18
  apply ten
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,-1,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,-3,0,0,-3,3] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-3,1,0,0,-3,0,0,0],[-5,0,1,0,-5,0,0,0],[-2,0,0,1,-2,0,0,0],[-1,0,0,0,0,0,0,0],[-3,0,0,0,-3,1,0,0],[-3,0,0,0,-3,0,1,0],[-6,0,0,0,-6,0,0,1],[-1,0,0,0,-1,0,0,0]] (target:=M2444) (by rfl) n2444
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,0,3,0,0,3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,3,0,-3,3,0,-3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,-1,1] (by decide +kernel) (by rfl)
def M2456 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-4),(0,0,1,0,0,2,0,-4),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,6,0,-4),(0,0,0,0,0,0,2,0)]
theorem n2456 : R M2456 G := by
  apply branch u v required M2456 false P34
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [2,1,2,-1,0,-2,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,1,0],[-1,1,0,0,0,0,0,0],[-2,2,-2,1,0,0,1,0],[-2,2,-2,0,1,0,1,0],[-1,1,-1,0,0,1,0,0],[-1,1,-1,0,0,0,1,0],[0,0,0,0,0,0,0,1],[-3,3,-3,0,0,0,2,0]] (target:=M2454) (by rfl) n2454
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,1,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,2,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [-1,0,1,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-2,1,0,1,-2,0,0,-2] (by decide +kernel) (by rfl)
def M2469 : List V := [(1,0,0,0,0,0,8,0),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,6,0),(0,0,0,1,0,0,4,2),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,0),(0,0,0,0,0,0,0,4)]
theorem n2469 : R M2469 G := by
  apply branch u v required M2469 false P16
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [8,7,0,0,0,0,0,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [24,-1,24,0,0,0,0,-4,12] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-4,-1,0,-4,0,-4,0,4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [48,-1,0,0,48,0,48,-28,-24] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-32,31,-32,0,0,0,0,-12,-16] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [4,-5,0,4,0,4,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[1,-1,0,0,2,0,1,0,-1],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,1,0],[-1,1,0,0,-1,0,-1,0,1]] (target:=M2468) (by rfl) n2468
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-32,-1,32,-32,0,-32,0,20,16] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-8,-1,8,0,-8,0,-8,4,8] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-24,-1,0,24,-24,24,-24,-4,12] (by decide +kernel) (by rfl)
def M2484 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,-2,4),(0,0,0,0,2,2,-2,-2),(0,0,0,0,0,4,-2,-2)]
theorem n2484 : R M2484 G := by
  apply branch u v required M2484 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,1,-1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,0,1,-1,0],[-1,0,1,0,-1,1,-1],[0,0,0,1,0,0,0],[-2,0,0,0,-1,2,-1],[-1,0,0,0,-1,2,-1],[-1,0,0,0,-1,1,0],[-2,0,0,0,-2,2,-1]] (target:=M2482) (by rfl) n2482
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,-1,1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-3,2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,0,0] (by decide +kernel) (by rfl)
def M2493 : List V := [(1,0,0,0,0,0,-2,4),(0,1,0,0,0,0,-10,12),(0,0,1,0,0,0,-6,8),(0,0,0,1,0,0,-8,10),(0,0,0,0,2,0,2,-4),(0,0,0,0,0,2,2,-4)]
theorem n2493 : R M2493 G := by
  apply branch u v required M2493 false P18
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,5,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,0,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,0,-1,0,0],[-1,0,1,0,-1,0,0],[-1,0,0,1,-1,0,0],[-1,0,0,0,0,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,0,0,0,-1,0,0]] (target:=M2491) (by rfl) n2491
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,1,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,-3,-1,4,0,0,4] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,-2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [4,1,-5,0,4,-4,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
def M2518 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,4,0,-4),(0,0,1,0,0,0,2,-2),(0,0,0,1,0,2,0,-2),(0,0,0,0,2,4,0,-4),(0,0,0,0,0,6,0,-4)]
theorem n2518 : R M2518 G := by
  apply branch u v required M2518 false P35
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,1,0,-1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,-2,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-2,3,-2,0,0,0,1],[-1,1,0,0,0,0,0],[-3,3,-3,1,0,0,2],[-2,2,-2,0,1,0,1],[-1,1,-1,0,0,1,0],[-1,1,-1,0,0,0,1],[-3,3,-3,0,0,0,2]] (target:=M2517) (by rfl) n2517
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,0,0,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,0,-2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,-1,1,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
def M2523 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,8,-4,0),(0,0,1,0,0,4,-2,0),(0,0,0,1,0,6,-4,0),(0,0,0,0,2,8,-4,0),(0,0,0,0,0,10,-4,0),(0,0,0,0,0,0,0,2)]
theorem n2523 : R M2523 G := by
  apply branch u v required M2523 false P78
  apply ten
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[2,2,1,0,0,2,-2,0],[1,1,0,1,0,1,-1,0],[2,2,0,0,1,2,-2,0],[2,2,0,0,0,3,-2,0],[2,2,0,0,0,2,-1,0],[1,1,0,0,0,1,-1,0],[0,0,0,0,0,0,0,1]] (target:=M1931) (by rfl) n1931
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,0,0,2,0,-1,2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,2,-2,0,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,0,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-1,0,2,-2,0,1,-2] (by decide +kernel) (by rfl)
def M2543 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,-4,0),(0,0,1,0,0,2,-2,0),(0,0,0,1,0,0,-4,2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2543 : R M2543 G := by
  apply branch u v required M2543 false P22
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,-1,0,0,0,0],[-1,0,0,0,0,0,0],[-1,0,-1,1,0,0,0],[-2,0,-2,0,1,0,1],[-1,0,-1,0,0,1,0],[-1,0,-1,0,0,0,1],[-2,0,-2,0,0,0,1]] (target:=M2540) (by rfl) n2540
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [2,1,-1,2,0,2,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,0,1,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,1,0,0,0,0,0],[-1,1,-1,1,0,0,0],[-1,1,-1,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[-1,1,-1,0,0,0,0]] (target:=M2542) (by rfl) n2542
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,0,0,-1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,1,1,0,-2,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-2,1,-1,2] (by decide +kernel) (by rfl)
def M2563 : List V := [(1,0,0,0,0,0,6,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,0),(0,0,0,1,0,0,8,2),(0,0,0,0,2,0,4,0),(0,0,0,0,0,2,4,0),(0,0,0,0,0,0,10,2)]
theorem n2563 : R M2563 G := by
  apply branch u v required M2563 false P47
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,-3,0,0,0,2,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,1,0,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,2,-2,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-2,1,0,-2,0,0,-2,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,0,-1,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [2,-1,-2,0,2,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1,-1,0,1,0],[0,0,1,0,0,0,0,0],[0,0,0,1,0,0,0,0],[-1,0,0,1,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,0,0,1,0],[-1,0,0,1,-1,0,1,1],[1,0,0,-1,1,0,-1,0]] (target:=M2562) (by rfl) n2562
def M2583 : List V := [(1,0,0,0,0,0,8,2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,4,2),(0,0,0,1,0,0,6,0),(0,0,0,0,2,0,2,0),(0,0,0,0,0,2,2,0),(0,0,0,0,0,0,10,2),(0,0,0,0,0,0,0,4)]
theorem n2583 : R M2583 G := by
  apply branch u v required M2583 false P24
  apply ten
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-6,-5,-1,0,0,6,0,3,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [9,-1,9,0,0,-9,9,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,-1,0,1,0,0,0],[0,0,1,0,0,0,0,0,0],[-1,0,0,0,0,1,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,1,0,0],[-1,0,0,-1,0,1,0,1,0],[1,0,0,1,0,-1,0,0,0]] (target:=M1839) (by rfl) n1839
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [47,-1,0,0,47,-47,0,-18,33] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [33,-34,33,0,0,0,33,14,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-33,32,0,-33,0,0,0,-19,10] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [31,-32,0,0,31,0,0,7,28] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [3,1,-4,3,0,0,-3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-3,1,2,0,-3,0,3,0,-2] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [6,1,-1,-6,6,0,0,-3,7] (by decide +kernel) (by rfl)
def M2593 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,0,-2),(0,0,0,0,0,6,0,-2),(0,0,0,0,0,0,2,-2)]
theorem n2593 : R M2593 G := by
  apply branch u v required M2593 false P76
  apply ten
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,0,0,-1,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,0,-1,0,-1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,0,1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,0,-1,0,0,0,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,2,0,-1,0,-1,0,0],[0,0,1,0,0,0,0,0],[-3,3,0,-2,0,-3,1,0],[-2,2,0,-2,1,-2,0,0],[-2,2,0,-2,0,-1,0,0],[-2,2,0,-2,0,-2,1,0],[-3,3,0,-3,0,-3,1,1],[-3,3,0,-3,0,-3,1,0]] (target:=M2592) (by rfl) n2592
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [-1,1,-1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0,0,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,-1,0,0] (by decide +kernel) (by rfl)
def M2606 : List V := [(1,0,0,0,0,0,4,-2),(0,1,0,0,0,0,2,0),(0,0,1,0,0,0,0,2),(0,0,0,1,0,0,6,-4),(0,0,0,0,2,0,6,-8),(0,0,0,0,0,2,6,-8),(0,0,0,0,0,0,10,-10)]
theorem n2606 : R M2606 G := by
  apply branch u v required M2606 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,1,0,0,-1,0,0],[3,0,4,0,0,-3,0,1],[0,0,0,1,0,0,0,0],[4,0,4,0,1,-4,0,1],[4,0,4,0,0,-3,0,1],[4,0,4,0,0,-4,1,1],[2,0,2,0,0,-2,0,1],[5,0,5,0,0,-5,0,2]] (target:=M2602) (by rfl) n2602
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-1,1,0,-1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,-1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-2,3,-1,0,-2,0,2,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [-1,0,1,0,-2,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M2620 : List V := [(1,0,0,0,0,0,0,6),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,0,-2),(0,0,0,1,0,0,0,-6),(0,0,0,0,2,0,0,-6),(0,0,0,0,0,2,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2620 : R M2620 G := by
  apply branch u v required M2620 false P30
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,0,0,0,0,-1,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,1,-1,-1,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-1,0,3,0,-3,0,3] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-3,-1,0,0,-3,3,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [3,-4,3,0,0,0,-3,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0],[-1,0,1,1,-1,0,0,0],[-1,0,1,0,0,0,0,0],[-1,0,1,0,-1,1,0,0],[-1,0,1,0,-1,0,1,0],[-1,0,1,0,-1,0,0,1],[-1,0,1,0,-1,0,0,0]] (target:=M2619) (by rfl) n2619
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,-1,1,0,0,-1] (by decide +kernel) (by rfl)
def M2643 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,2,2,-2),(0,0,1,0,0,2,4,-4),(0,0,0,1,0,0,4,-2),(0,0,0,0,2,2,0,-2),(0,0,0,0,0,4,0,-2)]
theorem n2643 : R M2643 G := by
  apply branch u v required M2643 false P19
  apply ten
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-2,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,1,0,1,0,0,-1],[-1,0,1,-1,0,0,0],[-1,0,0,0,0,0,0],[-2,0,0,-2,1,0,1],[1,0,0,1,0,1,-1],[1,0,0,1,0,0,0],[2,0,0,2,0,0,-1]] (target:=M2637) (by rfl) n2637
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,0,-1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,-1,0,0,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,-1,0,0,0,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [-1,-1,1,-1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,-2,0,1,-1,2] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[-1,0,1,1,-1,0,-1],[-2,0,0,3,-2,0,-2],[-2,0,0,2,-1,0,-2],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],[1,0,0,-1,1,0,1]] (target:=M2642) (by rfl) n2642
def M2674 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,0,2,0),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,4,-2,-4),(0,0,0,0,0,6,-2,-4)]
theorem n2674 : R M2674 G := by
  apply branch u v required M2674 false P45
  apply ten
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,1,0,0,-1,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,-1,0,0,0,0,0,0) [1,0,0,0,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-1,0,1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[-1,0,0,1,-1,1,0],[0,0,0,0,1,0,0],[1,0,0,0,1,0,0],[1,0,0,0,1,-1,1],[1,0,0,0,1,-1,0]] (target:=M2672) (by rfl) n2672
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [-1,2,-1,-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (-1,0,0,0,0,0,0,0) [1,-2,0,0,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1,0,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,-1,0,0,0,0,0) [1,0,-1,-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,0,-1,0,0,0,0) [1,0,0,-1,0,0,0] (by decide +kernel) (by rfl)
def M2680 : List V := [(1,0,0,0,0,2,0,0),(0,0,1,0,0,6,0,0),(0,0,0,1,0,4,0,0),(0,0,0,0,2,6,0,0),(0,0,0,0,0,8,0,0),(0,0,0,0,0,0,2,0),(0,0,0,0,0,0,0,2)]
theorem n2680 : R M2680 G := by
  exact symmetry u v required M2680 M325 P27 (move P27) (u (P27 0)) (v (P27 0)) (moved_u _) (moved_v _) pr27 [[-1,0,0,-1,1,0,1],[-1,1,0,-2,1,0,2],[-1,0,1,-3,2,0,3],[0,0,0,-4,3,0,3],[0,0,0,-4,3,1,3],[0,0,0,-4,3,0,4],[0,0,0,-1,1,0,0]] (by rfl) n325
def M2693 : List V := [(1,0,0,0,0,2,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,0,6,0,-4),(0,0,0,1,0,4,0,-2),(0,0,0,0,2,6,0,-6),(0,0,0,0,0,8,0,-6),(0,0,0,0,0,0,2,-2)]
theorem n2693 : R M2693 G := by
  exact symmetry u v required M2693 M1947 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0,0,0,0],[0,1,0,0,0,0,1],[0,0,0,1,0,0,-1],[0,0,1,0,0,0,-2],[0,0,0,0,1,0,-3],[0,0,0,0,0,1,-3],[0,0,0,0,0,0,-1]] (by rfl) n1947
#print axioms n1829
end Sun34.PaperC.Five
