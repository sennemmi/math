import r78_sound_sparsecert_7_319_base
import r78_sound_sparsecert_7_319_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_319PosLength : (pos s7_319Tab).length = 34 := by
  exact congrArg List.length s7_319PosLit
end SunDistinctPowers.EightLocal.R78
