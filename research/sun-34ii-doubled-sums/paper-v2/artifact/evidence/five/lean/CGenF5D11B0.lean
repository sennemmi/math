import CGenF5Level10
set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace Sun34.PaperC.Five
open Sun34.PaperC.DAG
variable {G:Type*} [AddCommGroup G]
def M2817 : List V := [(1,0,0,0,0,2,0,0),(0,0,0,0,2,-2,0,0)]
theorem n2817 : R M2817 G := by
  apply branch u v required M2817 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0],[1,1,1],[1,1,0]] (target:=M799) (by rfl) n799
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[-1,0,0],[0,0,1]] (target:=M1473) (by rfl) n1473
  · exact castRows u v required _ [[0,1,0],[-1,1,-1],[0,0,1]] (target:=M1725) (by rfl) n1725
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[0,0,1]] (target:=M1954) (by rfl) n1954
  · exact castRows u v required _ [[0,1,0],[-1,1,0],[0,0,1]] (target:=M2295) (by rfl) n2295
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0],[1,0,-1],[0,0,1]] (target:=M2551) (by rfl) n2551
  · exact castRows u v required _ [[0,1,0],[1,0,0],[0,0,1]] (target:=M2816) (by rfl) n2816
def M3465 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,0,0,0,2)]
theorem n3465 : R M3465 G := by
  exact symmetry u v required M3465 M3464 P3 (move P3) (u (P3 0)) (v (P3 0)) (moved_u _) (moved_v _) pr3 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n3464
def M4364 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,0,0,2,0),(0,0,0,1,2,0,-2,2)]
theorem n4364 : R M4364 G := by
  exact symmetry u v required M4364 M3983 P5 (move P5) (u (P5 0)) (v (P5 0)) (moved_u _) (moved_v _) pr5 [[1,0,0],[0,0,1],[0,1,0]] (by rfl) n3983
def M4924 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,-2,2,2,0),(0,0,1,0,0,0,2,0)]
theorem n4924 : R M4924 G := by
  apply branch u v required M4924 false P8
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,0,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,0]] (target:=M4404) (by rfl) n4404
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (target:=M4517) (by rfl) n4517
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M4612) (by rfl) n4612
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[-1,0,1,-1]] (target:=M4718) (by rfl) n4718
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,0]] (target:=M4840) (by rfl) n4840
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M4923) (by rfl) n4923
def M5114 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,0,2,0,-2),(0,0,1,0,0,0,2,0)]
theorem n5114 : R M5114 G := by
  apply branch u v required M5114 false P7
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[0,0,1,0],[0,0,0,1],[1,1,0,0]] (target:=M2298) (by rfl) n2298
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[1,0,0,1]] (target:=M4969) (by rfl) n4969
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,0,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,0,1],[-1,1,-1,0]] (target:=M5007) (by rfl) n5007
  · exact castRows u v required _ [[1,0,0,1],[0,0,1,0],[0,0,0,1],[-1,1,0,-1]] (target:=M5058) (by rfl) n5058
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M5065) (by rfl) n5065
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[1,0,-1,1]] (target:=M5065) (by rfl) n5065
  · exact castRows u v required _ [[-1,1,1,0],[0,0,1,0],[0,0,0,1],[1,0,-1,0]] (target:=M5058) (by rfl) n5058
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,1],[0,0,0,1],[-1,0,0,1]] (target:=M5113) (by rfl) n5113
def M5858 : List V := [(1,0,0,0,0,0,2,0),(0,1,0,0,0,-2,4,0),(0,0,0,0,2,0,-2,0)]
theorem n5858 : R M5858 G := by
  exact symmetry u v required M5858 M1954 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n1954
def M6757 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,0,1,4,-2,-2,2)]
theorem n6757 : R M6757 G := by
  apply branch u v required M6757 false P12
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-2,-2,1,0],[-2,-2,0,1],[1,1,0,0]] (target:=M6431) (by rfl) n6431
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,0,0],[0,0,0,1]] (target:=M6494) (by rfl) n6494
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[1,0,0,1]] (target:=M6530) (by rfl) n6530
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M6648) (by rfl) n6648
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M6704) (by rfl) n6704
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,1,-1],[-2,0,3,-2],[-2,0,2,-1],[1,0,-1,1]] (target:=M6431) (by rfl) n6431
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[1,0,0,1],[0,0,0,1]] (target:=M6756) (by rfl) n6756
def M7452 : List V := [(1,0,0,0,0,2,-2,2),(0,0,1,0,0,0,0,2),(0,0,0,0,2,-2,2,-2)]
theorem n7452 : R M7452 G := by
  apply branch u v required M7452 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[0,0,1,0],[1,1,0,1],[-1,-1,0,0]] (target:=M7088) (by rfl) n7088
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M7197) (by rfl) n7197
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,1,1],[0,0,1,0],[-1,1,-1,0],[-1,1,-1,-1]] (target:=M7201) (by rfl) n7201
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M7275) (by rfl) n7275
  · exact castRows u v required _ [[0,1,0,0],[1,0,1,1],[0,0,1,0],[0,0,0,1]] (target:=M7336) (by rfl) n7336
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M7408) (by rfl) n7408
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,1],[0,0,0,1]] (target:=M7451) (by rfl) n7451
def M7503 : List V := [(1,0,0,0,0,2,2,-2),(0,0,1,0,0,0,4,-2),(0,0,0,1,0,0,2,0),(0,0,0,0,2,-2,-2,2)]
theorem n7503 : R M7503 G := by
  exact symmetry u v required M7503 M7275 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]] (by rfl) n7275
def M7773 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,-2,0,0),(0,0,1,0,2,-2,2,0)]
theorem n7773 : R M7773 G := by
  exact symmetry u v required M7773 M6202 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n6202
def M9022 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,2,-2,2,0),(0,0,0,1,2,-2,4,-2)]
theorem n9022 : R M9022 G := by
  apply branch u v required M9022 false P9
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[-1,-1,0,1],[1,1,0,0]] (target:=M8817) (by rfl) n8817
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M8864) (by rfl) n8864
  · exact castRows u v required _ [[-1,1,-1,0],[-1,0,0,0],[-1,0,-1,1],[1,0,1,0]] (target:=M8878) (by rfl) n8878
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,-1,2,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[1,0,0,1],[1,-1,1,1],[1,-1,0,2],[-1,1,0,-1]] (target:=M8942) (by rfl) n8942
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,1,0],[0,0,0,1]] (target:=M9020) (by rfl) n9020
  · exact castRows u v required _ [[1,1,-1,1],[1,0,0,1],[1,0,-1,2],[-1,0,1,-1]] (target:=M9021) (by rfl) n9021
def M9025 : List V := [(1,0,0,0,0,2,0,0),(0,1,-1,0,0,2,-2,0),(0,0,0,0,2,-2,0,0)]
theorem n9025 : R M9025 G := by
  exact symmetry u v required M9025 M2551 P1 (move P1) (u (P1 0)) (v (P1 0)) (moved_u _) (moved_v _) pr1 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n2551
def M9575 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,0,0,0,2),(0,0,1,0,-2,0,2,2)]
theorem n9575 : R M9575 G := by
  apply branch u v required M9575 false P13
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [-1,-1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,0]] (target:=M9126) (by rfl) n9126
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,0,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[-1,1,0,-1]] (target:=M9238) (by rfl) n9238
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M9302) (by rfl) n9302
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[1,0,-1,1]] (target:=M9342) (by rfl) n9342
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,1,0]] (target:=M9450) (by rfl) n9450
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M9574) (by rfl) n9574
def M10096 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,2,-2,0,2),(0,0,1,0,0,-2,2,2)]
theorem n10096 : R M10096 G := by
  apply branch u v required M10096 false P7
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[0,0,0,1],[1,1,0,0]] (target:=M9646) (by rfl) n9646
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[-1,0,0,-1]] (target:=M9748) (by rfl) n9748
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,0]] (target:=M9861) (by rfl) n9861
  · exact castRows u v required _ [[1,0,1,0],[1,-1,2,0],[0,0,0,1],[-1,1,-1,0]] (target:=M9862) (by rfl) n9862
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,-1,1,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,1,0,0]] (target:=M9926) (by rfl) n9926
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,0,1,0],[1,0,-1,1]] (target:=M10011) (by rfl) n10011
  · exact terminal u v required _ (0,0,1,-1,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[-1,0,0,1]] (target:=M10095) (by rfl) n10095
def M10349 : List V := [(1,0,0,0,2,0,0,0),(0,1,-1,0,2,0,-2,0),(0,0,0,1,4,-2,0,0)]
theorem n10349 : R M10349 G := by
  apply branch u v required M10349 false P21
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-1,-1,1,0],[-2,-2,0,1],[1,1,0,0]] (target:=M10122) (by rfl) n10122
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,0],[0,0,0,1]] (target:=M10235) (by rfl) n10235
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,0],[0,0,0,1]] (target:=M10312) (by rfl) n10312
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,0],[-1,1,0,0],[0,0,0,1]] (target:=M10346) (by rfl) n10346
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[-1,1,0,0],[-1,1,0,-1]] (target:=M10347) (by rfl) n10347
  · exact terminal u v required _ (1,0,0,-1,0,0,0,0) [-1,1,1,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,0,-1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,0,-1,0,0,0,0) [1,0,1,0] (by decide +kernel) (by rfl)
def M10350 : List V := [(1,0,0,0,0,0,0,2),(0,1,-1,0,0,0,-2,2),(0,0,0,0,2,0,0,-2)]
theorem n10350 : R M10350 G := by
  exact symmetry u v required M10350 M2816 P4 (move P4) (u (P4 0)) (v (P4 0)) (moved_u _) (moved_v _) pr4 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n2816
def M10658 : List V := [(1,0,0,0,0,0,2,0),(0,0,1,-1,0,0,2,-2),(0,0,0,0,2,0,-2,0)]
theorem n10658 : R M10658 G := by
  exact symmetry u v required M10658 M2551 P2 (move P2) (u (P2 0)) (v (P2 0)) (moved_u _) (moved_v _) pr2 [[1,0,0],[0,1,0],[0,0,1]] (by rfl) n2551
def M11015 : List V := [(1,0,0,0,2,0,0,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2)]
theorem n11015 : R M11015 G := by
  apply branch u v required M11015 false P8
  apply ten
  · exact castRows u v required _ [[-1,0,0,0],[-2,-2,1,0],[-2,-2,0,1],[1,1,0,0]] (target:=M10810) (by rfl) n10810
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[0,0,1,0],[0,0,0,1]] (target:=M10921) (by rfl) n10921
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,-1],[-1,0,0,0],[1,0,0,1]] (target:=M3986) (by rfl) n3986
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[0,0,1,0],[0,0,0,1]] (target:=M10969) (by rfl) n10969
  · exact castRows u v required _ [[0,1,0,0],[0,0,1,0],[0,0,0,1],[1,-1,1,0]] (target:=M10970) (by rfl) n10970
  · exact castRows u v required _ [[-1,2,0,-1],[-2,2,1,-2],[-2,2,0,-1],[1,-1,0,1]] (target:=M11012) (by rfl) n11012
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [-1,1,-1,0] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,-2,1] (by decide +kernel) (by rfl)
def M11190 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,-1,-2,2,2,-2),(0,0,1,-1,0,0,2,-2)]
theorem n11190 : R M11190 G := by
  apply branch u v required M11190 false P8
  apply ten
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,1,1,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,0,0],[-1,0,-1,1],[-1,0,-1,0]] (target:=M11058) (by rfl) n11058
  · exact terminal u v required _ (1,0,-1,0,0,0,0,0) [1,1,0,0] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,0,1,0],[-1,0,0,1],[-1,0,0,0]] (target:=M4404) (by rfl) n4404
  · exact castRows u v required _ [[0,1,0,0],[-1,1,0,0],[-1,1,-1,1],[-1,1,-1,0]] (target:=M11159) (by rfl) n11159
  · exact terminal u v required _ (1,-1,0,0,0,0,0,0) [1,0,-1,1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[0,1,0,0],[-1,1,1,0],[-1,1,0,1],[-1,1,0,0]] (target:=M11058) (by rfl) n11058
  · exact castRows u v required _ [[0,1,0,0],[1,0,0,1],[0,0,0,1],[-1,0,1,-1]] (target:=M11188) (by rfl) n11188
  · exact terminal u v required _ (0,1,-1,0,0,0,0,0) [1,0,0,-1] (by decide +kernel) (by rfl)
  · exact castRows u v required _ [[-1,1,0,1],[1,0,1,-1],[0,0,0,1],[1,0,0,-1]] (target:=M11189) (by rfl) n11189
def M11328 : List V := [(1,0,0,0,2,0,0,0),(0,1,0,0,4,2,-4,0),(0,0,1,0,4,0,-2,0),(0,0,0,1,4,0,-4,2)]
theorem n11328 : R M11328 G := by
  exact symmetry u v required M11328 M11319 P26 (move P26) (u (P26 0)) (v (P26 0)) (moved_u _) (moved_v _) pr26 [[-1,0,0,0],[-1,0,1,0],[-1,1,0,0],[-1,0,0,1]] (by rfl) n11319
#print axioms n2817
end Sun34.PaperC.Five
