import r78_sound_sparsecert_8_323_base
import r78_sound_triFast
import r78_sound_sparsecert_8_323_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_323Tri16 : triBlock s8_323Tab s8_323Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel
theorem s8_323Tri20 : triBlock s8_323Tab s8_323Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel

theorem s8_323Tri24 : triBlock s8_323Tab s8_323Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel
theorem s8_323Tri28 : triBlock s8_323Tab s8_323Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
