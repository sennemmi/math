import r78_sound_sparsecert_7_341_base
import r78_sound_triFast
import r78_sound_sparsecert_7_341_poslit
import r78_sound_sparsecert_7_341_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_341Tri24 : triBlock s7_341Tab s7_341Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_341PosLit,s7_341SeedsLit]
  decide +kernel
theorem s7_341Tri28 : triBlock s7_341Tab s7_341Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_341PosLit,s7_341SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
