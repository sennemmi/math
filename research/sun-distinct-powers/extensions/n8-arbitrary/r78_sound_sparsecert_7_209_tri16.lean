import r78_sound_sparsecert_7_209_base
import r78_sound_triFast
import r78_sound_sparsecert_7_209_poslit
import r78_sound_sparsecert_7_209_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_209Tri16 : triBlock s7_209Tab s7_209Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_209PosLit,s7_209SeedsLit]
  decide +kernel
theorem s7_209Tri20 : triBlock s7_209Tab s7_209Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_209PosLit,s7_209SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
