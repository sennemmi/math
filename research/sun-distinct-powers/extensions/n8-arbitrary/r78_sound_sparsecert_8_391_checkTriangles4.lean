import r78_sound_sparsecert_8_391_base
import r78_sound_triFast
import r78_sound_sparsecert_8_391_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_391Tri32 : triBlock s8_391Tab s8_391Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_391PosLit,s8_391SeedsLit]
  decide +kernel
theorem s8_391Tri36 : triBlock s8_391Tab s8_391Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_391PosLit,s8_391SeedsLit]
  decide +kernel

theorem s8_391Tri40 : triBlock s8_391Tab s8_391Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_391PosLit,s8_391SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
