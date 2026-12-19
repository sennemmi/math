import r78_sound_sparsecert_8_253_base
import r78_sound_sparsecert_8_253_poslit
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_253PosLength : (pos s8_253Tab).length = 42 := by
  exact congrArg List.length s8_253PosLit

theorem s8_253RootOK : (s8_253Root.all fun i => decide (i < s8_253Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
