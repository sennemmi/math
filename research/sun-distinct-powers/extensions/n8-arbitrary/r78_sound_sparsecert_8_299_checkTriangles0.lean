import r78_sound_sparsecert_8_299_base
import r78_sound_triFast
import r78_sound_sparsecert_8_299_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_299Tri0 : triBlock s8_299Tab s8_299Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
theorem s8_299Tri4 : triBlock s8_299Tab s8_299Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel

theorem s8_299Tri8 : triBlock s8_299Tab s8_299Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
theorem s8_299Tri12 : triBlock s8_299Tab s8_299Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
