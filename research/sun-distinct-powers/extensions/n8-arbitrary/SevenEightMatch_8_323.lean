import r78_sound_cert_8_323
import SevenEightCoverageBridge
import SevenEightIndex
namespace SunDistinctPowers.EightLocal
open R78
set_option maxRecDepth 24000
private theorem cells (r : ℕ) (hr : r < s8_323Tab.d) : CellOK s8_323Tab r := by
  change r < 323 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_323Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_323Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_323Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_323Range240 (by omega) (by omega)
  exact cellOK_of_block s8_323Range320 (by omega) (by omega)
private theorem triangles (x : ℕ) (hx : x∈pos s8_323Tab)
    (y : ℕ) (hy : y∈pos s8_323Tab) : triAt s8_323Tab s8_323Seeds x y = true := by
  obtain ⟨i,hi,hei⟩ := r78_mem_index hx
  rw [← hei]
  have hk : i < 42 := by simpa only [s8_323PosLength] using hi
  by_cases h0 : i < 4
  · exact triAt_of_block s8_323Tri0 (by omega) (by omega) hi hy
  by_cases h4 : i < 8
  · exact triAt_of_block s8_323Tri4 (by omega) (by omega) hi hy
  by_cases h8 : i < 12
  · exact triAt_of_block s8_323Tri8 (by omega) (by omega) hi hy
  by_cases h12 : i < 16
  · exact triAt_of_block s8_323Tri12 (by omega) (by omega) hi hy
  by_cases h16 : i < 20
  · exact triAt_of_block s8_323Tri16 (by omega) (by omega) hi hy
  by_cases h20 : i < 24
  · exact triAt_of_block s8_323Tri20 (by omega) (by omega) hi hy
  by_cases h24 : i < 28
  · exact triAt_of_block s8_323Tri24 (by omega) (by omega) hi hy
  by_cases h28 : i < 32
  · exact triAt_of_block s8_323Tri28 (by omega) (by omega) hi hy
  by_cases h32 : i < 36
  · exact triAt_of_block s8_323Tri32 (by omega) (by omega) hi hy
  by_cases h36 : i < 40
  · exact triAt_of_block s8_323Tri36 (by omega) (by omega) hi hy
  exact triAt_of_block s8_323Tri40 (by omega) (by omega) hi hy
theorem r78_match_8_323 (hd : 1<323) (hmin : 9<Nat.minFac 323)
    (hpp : ¬ PositivePrimePower 323) : ConsecutiveUnitMatching 323 8 :=
  r78_discharge_table s8_323Tab s8_323Seeds (by decide) (by decide) hmin hpp
    cells triangles s8_323Bag s8_323IV s8_323NoCompletion
#print axioms r78_match_8_323
end SunDistinctPowers.EightLocal
