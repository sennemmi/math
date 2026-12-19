import r78_sound_sparsecert_8_403_base
import r78_sound_triFast
import r78_sound_sparsecert_8_403_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_403Tri0 : triBlock s8_403Tab s8_403Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
theorem s8_403Tri4 : triBlock s8_403Tab s8_403Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel

theorem s8_403Tri8 : triBlock s8_403Tab s8_403Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
theorem s8_403Tri12 : triBlock s8_403Tab s8_403Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
