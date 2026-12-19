import r78_sound_sparsecert_8_253_base
import r78_sound_triFast
import r78_sound_sparsecert_8_253_poslit
import r78_sound_sparsecert_8_253_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_253Tri16 : triBlock s8_253Tab s8_253Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_253PosLit,s8_253SeedsLit]
  decide +kernel

theorem s8_253Tri20 : triBlock s8_253Tab s8_253Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_253PosLit,s8_253SeedsLit]
  decide +kernel

theorem s8_253Tri24 : triBlock s8_253Tab s8_253Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_253PosLit,s8_253SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
