import r78_sound_sparsecert_8_323_base
import r78_sound_triFast
import r78_sound_sparsecert_8_323_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_323Tri32 : triBlock s8_323Tab s8_323Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel
theorem s8_323Tri36 : triBlock s8_323Tab s8_323Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel

theorem s8_323Tri40 : triBlock s8_323Tab s8_323Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_323PosLit,s8_323SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
