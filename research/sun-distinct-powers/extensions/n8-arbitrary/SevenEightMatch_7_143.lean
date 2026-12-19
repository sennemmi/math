import r78_sound_cert_7_143
import SevenEightCoverageBasic
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s7_143Tab.d) : CellOK s7_143Tab r := by
  change r < 143 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s7_143Range0 (by omega) (by omega)
  exact cellOK_of_block s7_143Range80 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s7_143Tab)
    (y : ℕ) (hy : y∈pos s7_143Tab) : triAt s7_143Tab s7_143Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 34 := by simpa only [s7_143PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s7_143Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s7_143Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s7_143Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s7_143Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s7_143Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s7_143Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s7_143Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s7_143Tri28 (by omega) (by omega) hi hy
  exact triAt_of_block s7_143Tri32 (by omega) (by omega) hi hy
theorem r78_match_7_143 (hd : 1<143) (hmin : 9<Nat.minFac 143)
    (hpp : ¬ PositivePrimePower 143) : ConsecutiveUnitMatching 143 7 :=
  r78_discharge_table_basic s7_143Tab s7_143Seeds (by decide) (by decide) hmin hpp
    cells triangles s7_143Bag s7_143IV s7_143NoCompletion (r78_seven_no_doubling_premise _)
#print axioms r78_match_7_143
end SunDistinctPowers.EightLocal
