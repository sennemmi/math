import r78_sound_sparsecert_8_187_base
import r78_sound_triFast
import r78_sound_sparsecert_8_187_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_187Tri0 : triBlock s8_187Tab s8_187Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_187PosLit,s8_187SeedsLit]
  decide +kernel
theorem s8_187Tri4 : triBlock s8_187Tab s8_187Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_187PosLit,s8_187SeedsLit]
  decide +kernel

theorem s8_187Tri8 : triBlock s8_187Tab s8_187Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_187PosLit,s8_187SeedsLit]
  decide +kernel
theorem s8_187Tri12 : triBlock s8_187Tab s8_187Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_187PosLit,s8_187SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
