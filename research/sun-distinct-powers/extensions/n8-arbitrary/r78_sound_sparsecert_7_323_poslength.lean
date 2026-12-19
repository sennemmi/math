import r78_sound_sparsecert_7_323_base
import r78_sound_sparsecert_7_323_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_323PosLength : (pos s7_323Tab).length = 34 := by
  exact congrArg List.length s7_323PosLit
end SunDistinctPowers.EightLocal.R78
