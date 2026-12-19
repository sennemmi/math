import r78_sound_sparsecert_7_253_base
import r78_sound_sparsecert_7_253_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_253PosLength : (pos s7_253Tab).length = 34 := by
  exact congrArg List.length s7_253PosLit
end SunDistinctPowers.EightLocal.R78
