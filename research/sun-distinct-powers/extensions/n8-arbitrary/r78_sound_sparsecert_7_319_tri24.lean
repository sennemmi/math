import r78_sound_sparsecert_7_319_base
import r78_sound_triFast
import r78_sound_sparsecert_7_319_poslit
import r78_sound_sparsecert_7_319_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_319Tri24 : triBlock s7_319Tab s7_319Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_319PosLit,s7_319SeedsLit]
  decide +kernel
theorem s7_319Tri28 : triBlock s7_319Tab s7_319Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_319PosLit,s7_319SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
