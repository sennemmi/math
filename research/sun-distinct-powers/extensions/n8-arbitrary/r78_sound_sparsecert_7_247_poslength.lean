import r78_sound_sparsecert_7_247_base
import r78_sound_sparsecert_7_247_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_247PosLength : (pos s7_247Tab).length = 34 := by
  exact congrArg List.length s7_247PosLit
end SunDistinctPowers.EightLocal.R78
