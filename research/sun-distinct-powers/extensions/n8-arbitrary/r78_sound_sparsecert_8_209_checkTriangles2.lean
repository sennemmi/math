import r78_sound_sparsecert_8_209_base
import r78_sound_triFast
import r78_sound_sparsecert_8_209_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_209Tri16 : triBlock s8_209Tab s8_209Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel
theorem s8_209Tri20 : triBlock s8_209Tab s8_209Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel

theorem s8_209Tri24 : triBlock s8_209Tab s8_209Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel
theorem s8_209Tri28 : triBlock s8_209Tab s8_209Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
