import r78_sound_sparsecert_8_319_base
import r78_sound_triFast
import r78_sound_sparsecert_8_319_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_319Tri32 : triBlock s8_319Tab s8_319Seeds 32 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel
theorem s8_319Tri36 : triBlock s8_319Tab s8_319Seeds 36 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel

theorem s8_319Tri40 : triBlock s8_319Tab s8_319Seeds 40 2 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
