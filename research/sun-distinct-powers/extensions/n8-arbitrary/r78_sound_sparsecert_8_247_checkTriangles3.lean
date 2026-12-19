import r78_sound_sparsecert_8_247_base
import r78_sound_triFast
import r78_sound_sparsecert_8_247_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_247Tri12 : triBlock s8_247Tab s8_247Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_247PosLit,s8_247SeedsLit]
  decide +kernel

theorem s8_247Tri16 : triBlock s8_247Tab s8_247Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_247PosLit,s8_247SeedsLit]
  decide +kernel

theorem s8_247Tri20 : triBlock s8_247Tab s8_247Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_247PosLit,s8_247SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
