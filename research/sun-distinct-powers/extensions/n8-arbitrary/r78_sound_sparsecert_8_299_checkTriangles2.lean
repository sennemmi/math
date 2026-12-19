import r78_sound_sparsecert_8_299_base
import r78_sound_triFast
import r78_sound_sparsecert_8_299_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_299Tri16 : triBlock s8_299Tab s8_299Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
theorem s8_299Tri20 : triBlock s8_299Tab s8_299Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel

theorem s8_299Tri24 : triBlock s8_299Tab s8_299Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
theorem s8_299Tri28 : triBlock s8_299Tab s8_299Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_299PosLit,s8_299SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
