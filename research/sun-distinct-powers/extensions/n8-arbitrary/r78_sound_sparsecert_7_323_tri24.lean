import r78_sound_sparsecert_7_323_base
import r78_sound_triFast
import r78_sound_sparsecert_7_323_poslit
import r78_sound_sparsecert_7_323_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_323Tri24 : triBlock s7_323Tab s7_323Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_323PosLit,s7_323SeedsLit]
  decide +kernel
theorem s7_323Tri28 : triBlock s7_323Tab s7_323Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_323PosLit,s7_323SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
