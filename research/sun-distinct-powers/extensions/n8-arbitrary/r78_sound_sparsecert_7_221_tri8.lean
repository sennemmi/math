import r78_sound_sparsecert_7_221_base
import r78_sound_triFast
import r78_sound_sparsecert_7_221_poslit
import r78_sound_sparsecert_7_221_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_221Tri8 : triBlock s7_221Tab s7_221Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_221PosLit,s7_221SeedsLit]
  decide +kernel
theorem s7_221Tri12 : triBlock s7_221Tab s7_221Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_221PosLit,s7_221SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
