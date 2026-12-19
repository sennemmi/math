import r78_sound_sparsecert_7_187_base
import r78_sound_sparsecert_7_187_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_187PosLength : (pos s7_187Tab).length = 34 := by
  exact congrArg List.length s7_187PosLit
end SunDistinctPowers.EightLocal.R78
