import r78_sound_sparsecert_8_143_base
import r78_sound_triFast
import r78_sound_sparsecert_8_143_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_143Tri32 : triBlock s8_143Tab s8_143Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel
theorem s8_143Tri36 : triBlock s8_143Tab s8_143Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel

theorem s8_143Tri40 : triBlock s8_143Tab s8_143Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_143PosLit,s8_143SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
