import r78_sound_sparsecert_8_221_base
import r78_sound_triFast
import r78_sound_sparsecert_8_221_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_221Tri16 : triBlock s8_221Tab s8_221Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
theorem s8_221Tri20 : triBlock s8_221Tab s8_221Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel

theorem s8_221Tri24 : triBlock s8_221Tab s8_221Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
theorem s8_221Tri28 : triBlock s8_221Tab s8_221Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_221PosLit,s8_221SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
