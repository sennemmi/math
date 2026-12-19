import r78_sound_sparsecert_7_247_base
import r78_sound_triFast
import r78_sound_sparsecert_7_247_poslit
import r78_sound_sparsecert_7_247_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_247Tri24 : triBlock s7_247Tab s7_247Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_247PosLit,s7_247SeedsLit]
  decide +kernel
theorem s7_247Tri28 : triBlock s7_247Tab s7_247Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_247PosLit,s7_247SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
