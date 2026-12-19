import r78_sound_sparsecert_8_143_base
import r78_sound_triFast
import r78_sound_sparsecert_8_143_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_143Tri16 : triBlock s8_143Tab s8_143Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel
theorem s8_143Tri20 : triBlock s8_143Tab s8_143Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel

theorem s8_143Tri24 : triBlock s8_143Tab s8_143Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel
theorem s8_143Tri28 : triBlock s8_143Tab s8_143Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
