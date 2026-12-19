import r78_sound_cert_7_247
import SevenEightCoverageBasic
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s7_247Tab.d) : CellOK s7_247Tab r := by
  change r < 247 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s7_247Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s7_247Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s7_247Range160 (by omega) (by omega)
  exact cellOK_of_block s7_247Range240 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s7_247Tab)
    (y : ℕ) (hy : y∈pos s7_247Tab) : triAt s7_247Tab s7_247Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 34 := by simpa only [s7_247PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s7_247Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s7_247Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s7_247Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s7_247Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s7_247Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s7_247Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s7_247Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s7_247Tri28 (by omega) (by omega) hi hy
  exact triAt_of_block s7_247Tri32 (by omega) (by omega) hi hy
theorem r78_match_7_247 (hd : 1<247) (hmin : 9<Nat.minFac 247)
    (hpp : ¬ PositivePrimePower 247) : ConsecutiveUnitMatching 247 7 :=
  r78_discharge_table_basic s7_247Tab s7_247Seeds (by decide) (by decide) hmin hpp
    cells triangles s7_247Bag s7_247IV s7_247NoCompletion (r78_seven_no_doubling_premise _)
#print axioms r78_match_7_247
end SunDistinctPowers.EightLocal
