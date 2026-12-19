import r78_sound_sparsecert_7_341_base
import r78_sound_sparsecert_7_341_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_341PosLength : (pos s7_341Tab).length = 34 := by
  exact congrArg List.length s7_341PosLit
end SunDistinctPowers.EightLocal.R78
