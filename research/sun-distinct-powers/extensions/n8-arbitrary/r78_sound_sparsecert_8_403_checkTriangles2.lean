import r78_sound_sparsecert_8_403_base
import r78_sound_triFast
import r78_sound_sparsecert_8_403_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_403Tri16 : triBlock s8_403Tab s8_403Seeds 16 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
theorem s8_403Tri20 : triBlock s8_403Tab s8_403Seeds 20 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel

theorem s8_403Tri24 : triBlock s8_403Tab s8_403Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
theorem s8_403Tri28 : triBlock s8_403Tab s8_403Seeds 28 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s8_403PosLit,s8_403SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
