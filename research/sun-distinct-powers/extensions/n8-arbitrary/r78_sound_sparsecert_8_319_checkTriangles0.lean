import r78_sound_sparsecert_8_319_base
import r78_sound_triFast
import r78_sound_sparsecert_8_319_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_319Tri0 : triBlock s8_319Tab s8_319Seeds 0 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel
theorem s8_319Tri4 : triBlock s8_319Tab s8_319Seeds 4 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel

theorem s8_319Tri8 : triBlock s8_319Tab s8_319Seeds 8 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel
theorem s8_319Tri12 : triBlock s8_319Tab s8_319Seeds 12 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_319PosLit,s8_319SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
