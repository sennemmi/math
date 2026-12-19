import r78_sound_cert_8_143
import SevenEightCoverageBridge
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s8_143Tab.d) : CellOK s8_143Tab r := by
  change r < 143 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_143Range0 (by omega) (by omega)
  exact cellOK_of_block s8_143Range80 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s8_143Tab)
    (y : ℕ) (hy : y∈pos s8_143Tab) : triAt s8_143Tab s8_143Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 42 := by simpa only [s8_143PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s8_143Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s8_143Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s8_143Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s8_143Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s8_143Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s8_143Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s8_143Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s8_143Tri28 (by omega) (by omega) hi hy
  by_cases h32 : i < 36
  · exact triAt_of_block s8_143Tri32 (by omega) (by omega) hi hy
  by_cases h36 : i < 40
  · exact triAt_of_block s8_143Tri36 (by omega) (by omega) hi hy
  exact triAt_of_block s8_143Tri40 (by omega) (by omega) hi hy
theorem r78_match_8_143 (hd : 1<143) (hmin : 9<Nat.minFac 143)
    (hpp : ¬ PositivePrimePower 143) : ConsecutiveUnitMatching 143 8 :=
  r78_discharge_table s8_143Tab s8_143Seeds (by decide) (by decide) hmin hpp
    cells triangles s8_143Bag s8_143IV s8_143NoCompletion
#print axioms r78_match_8_143
end SunDistinctPowers.EightLocal
