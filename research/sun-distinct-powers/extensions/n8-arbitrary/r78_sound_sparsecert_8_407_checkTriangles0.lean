import r78_sound_sparsecert_8_407_base
import r78_sound_triFast
import r78_sound_sparsecert_8_407_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_407Tri0 : triBlock s8_407Tab s8_407Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_407PosLit,s8_407SeedsLit]
  decide +kernel
theorem s8_407Tri4 : triBlock s8_407Tab s8_407Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_407PosLit,s8_407SeedsLit]
  decide +kernel

theorem s8_407Tri8 : triBlock s8_407Tab s8_407Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_407PosLit,s8_407SeedsLit]
  decide +kernel
theorem s8_407Tri12 : triBlock s8_407Tab s8_407Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_407PosLit,s8_407SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
