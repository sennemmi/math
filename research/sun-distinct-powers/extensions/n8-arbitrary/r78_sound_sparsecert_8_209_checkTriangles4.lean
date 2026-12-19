import r78_sound_sparsecert_8_209_base
import r78_sound_triFast
import r78_sound_sparsecert_8_209_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_209Tri32 : triBlock s8_209Tab s8_209Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel
theorem s8_209Tri36 : triBlock s8_209Tab s8_209Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel

theorem s8_209Tri40 : triBlock s8_209Tab s8_209Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_209PosLit,s8_209SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
