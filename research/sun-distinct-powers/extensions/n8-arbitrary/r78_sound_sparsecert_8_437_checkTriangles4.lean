import r78_sound_sparsecert_8_437_base
import r78_sound_triFast
import r78_sound_sparsecert_8_437_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_437Tri32 : triBlock s8_437Tab s8_437Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_437PosLit,s8_437SeedsLit]
  decide +kernel
theorem s8_437Tri36 : triBlock s8_437Tab s8_437Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_437PosLit,s8_437SeedsLit]
  decide +kernel

theorem s8_437Tri40 : triBlock s8_437Tab s8_437Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_437PosLit,s8_437SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
