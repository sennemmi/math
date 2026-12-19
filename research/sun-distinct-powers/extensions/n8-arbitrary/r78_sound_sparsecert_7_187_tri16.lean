import r78_sound_sparsecert_7_187_base
import r78_sound_triFast
import r78_sound_sparsecert_7_187_poslit
import r78_sound_sparsecert_7_187_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_187Tri16 : triBlock s7_187Tab s7_187Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_187PosLit,s7_187SeedsLit]
  decide +kernel
theorem s7_187Tri20 : triBlock s7_187Tab s7_187Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_187PosLit,s7_187SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
