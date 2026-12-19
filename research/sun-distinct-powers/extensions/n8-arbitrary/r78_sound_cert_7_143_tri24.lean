import r78_sound_cert_7_143_base
import r78_sound_triFast
import r78_sound_cert_7_143_poslit
import r78_sound_cert_7_143_seedslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_143Tri24 : triBlock s7_143Tab s7_143Seeds 24 4 = true := by
  rw [← r78_triBlockFast_eq]
  unfold r78_triBlockFast
  rw [s7_143PosLit,s7_143SeedsLit]
  decide +kernel
end SunDistinctPowers.EightLocal.R78
