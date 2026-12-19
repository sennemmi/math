import r78_sound_sparsecert_7_253_base
import r78_sound_triFast
import r78_sound_sparsecert_7_253_poslit
import r78_sound_sparsecert_7_253_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_253Tri8 : triBlock s7_253Tab s7_253Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_253PosLit,s7_253SeedsLit]
  decide +kernel
theorem s7_253Tri12 : triBlock s7_253Tab s7_253Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_253PosLit,s7_253SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
