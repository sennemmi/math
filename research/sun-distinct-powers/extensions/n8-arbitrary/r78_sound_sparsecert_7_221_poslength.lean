import r78_sound_sparsecert_7_221_base
import r78_sound_sparsecert_7_221_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_221PosLength : (pos s7_221Tab).length = 34 := by
  exact congrArg List.length s7_221PosLit
end SunDistinctPowers.EightLocal.R78
