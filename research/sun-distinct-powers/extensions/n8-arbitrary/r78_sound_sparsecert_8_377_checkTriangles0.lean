import r78_sound_sparsecert_8_377_base
import r78_sound_triFast
import r78_sound_sparsecert_8_377_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_377Tri0 : triBlock s8_377Tab s8_377Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel
theorem s8_377Tri4 : triBlock s8_377Tab s8_377Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel

theorem s8_377Tri8 : triBlock s8_377Tab s8_377Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel
theorem s8_377Tri12 : triBlock s8_377Tab s8_377Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
