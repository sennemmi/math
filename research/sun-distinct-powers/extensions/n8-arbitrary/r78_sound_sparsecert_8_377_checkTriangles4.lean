import r78_sound_sparsecert_8_377_base
import r78_sound_triFast
import r78_sound_sparsecert_8_377_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_377Tri32 : triBlock s8_377Tab s8_377Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel
theorem s8_377Tri36 : triBlock s8_377Tab s8_377Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel

theorem s8_377Tri40 : triBlock s8_377Tab s8_377Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_377PosLit,s8_377SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
