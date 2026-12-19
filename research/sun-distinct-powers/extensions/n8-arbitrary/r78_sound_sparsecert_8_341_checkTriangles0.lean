import r78_sound_sparsecert_8_341_base
import r78_sound_triFast
import r78_sound_sparsecert_8_341_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_341Tri0 : triBlock s8_341Tab s8_341Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_341PosLit,s8_341SeedsLit]
  decide +kernel
theorem s8_341Tri4 : triBlock s8_341Tab s8_341Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_341PosLit,s8_341SeedsLit]
  decide +kernel

theorem s8_341Tri8 : triBlock s8_341Tab s8_341Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_341PosLit,s8_341SeedsLit]
  decide +kernel
theorem s8_341Tri12 : triBlock s8_341Tab s8_341Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_341PosLit,s8_341SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
