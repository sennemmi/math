import r78_sound_sparsecert_8_221_base
import r78_sound_triFast
import r78_sound_sparsecert_8_221_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_221Tri0 : triBlock s8_221Tab s8_221Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
theorem s8_221Tri4 : triBlock s8_221Tab s8_221Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel

theorem s8_221Tri8 : triBlock s8_221Tab s8_221Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
theorem s8_221Tri12 : triBlock s8_221Tab s8_221Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
