import r78_sound_sparsecert_8_187_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_187PosLit : pos s8_187Tab = [2,3,4,5,6,7,8,24,27,32,38,39,47,48,54,63,64,65,71,75,76,81,94,95,96,97,107,108,113,117,125,126,127,134,141,142,150,151,156,157,161,164] := by decide +kernel

theorem s8_187SeedsLit : s8_187Seeds = [[1,3,24],[1,3,117],[1,4,24],[1,4,32],[1,4,117],[1,4,134],[1,4,156],[1,6,48],[1,6,117],[1,7,81],[1,7,134],[1,7,141],[1,7,164],[1,8,64],[1,8,81],[1,8,134],[1,27,65],[1,27,127]] := by decide +kernel

theorem s8_187PosLength : (pos s8_187Tab).length = 42 := by
  exact congrArg List.length s8_187PosLit

theorem s8_187RootOK : (s8_187Root.all fun i => decide (i < s8_187Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
