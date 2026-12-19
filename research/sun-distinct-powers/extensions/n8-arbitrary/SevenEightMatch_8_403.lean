import r78_sound_cert_8_403
import SevenEightCoverageBridge
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s8_403Tab.d) : CellOK s8_403Tab r := by
  change r < 403 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_403Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_403Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_403Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_403Range240 (by omega) (by omega)
  by_cases h320 : r < 400
  · exact cellOK_of_block s8_403Range320 (by omega) (by omega)
  exact cellOK_of_block s8_403Range400 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s8_403Tab)
    (y : ℕ) (hy : y∈pos s8_403Tab) : triAt s8_403Tab s8_403Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 42 := by simpa only [s8_403PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s8_403Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s8_403Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s8_403Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s8_403Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s8_403Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s8_403Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s8_403Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s8_403Tri28 (by omega) (by omega) hi hy
  by_cases h32 : i < 36
  · exact triAt_of_block s8_403Tri32 (by omega) (by omega) hi hy
  by_cases h36 : i < 40
  · exact triAt_of_block s8_403Tri36 (by omega) (by omega) hi hy
  exact triAt_of_block s8_403Tri40 (by omega) (by omega) hi hy
theorem r78_match_8_403 (hd : 1<403) (hmin : 9<Nat.minFac 403)
    (hpp : ¬ PositivePrimePower 403) : ConsecutiveUnitMatching 403 8 :=
  r78_discharge_table s8_403Tab s8_403Seeds (by decide) (by decide) hmin hpp
    cells triangles s8_403Bag s8_403IV s8_403NoCompletion
#print axioms r78_match_8_403
end SunDistinctPowers.EightLocal
