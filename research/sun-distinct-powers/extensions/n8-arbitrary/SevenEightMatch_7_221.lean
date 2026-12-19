import r78_sound_cert_7_221
import SevenEightCoverageBasic
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s7_221Tab.d) : CellOK s7_221Tab r := by
  change r < 221 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s7_221Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s7_221Range80 (by omega) (by omega)
  exact cellOK_of_block s7_221Range160 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s7_221Tab)
    (y : ℕ) (hy : y∈pos s7_221Tab) : triAt s7_221Tab s7_221Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 34 := by simpa only [s7_221PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s7_221Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s7_221Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s7_221Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s7_221Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s7_221Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s7_221Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s7_221Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s7_221Tri28 (by omega) (by omega) hi hy
  exact triAt_of_block s7_221Tri32 (by omega) (by omega) hi hy
theorem r78_match_7_221 (hd : 1<221) (hmin : 9<Nat.minFac 221)
    (hpp : ¬ PositivePrimePower 221) : ConsecutiveUnitMatching 221 7 :=
  r78_discharge_table_basic s7_221Tab s7_221Seeds (by decide) (by decide) hmin hpp
    cells triangles s7_221Bag s7_221IV s7_221NoCompletion (r78_seven_no_doubling_premise _)
#print axioms r78_match_7_221
end SunDistinctPowers.EightLocal
