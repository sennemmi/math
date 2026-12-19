import r78_sound_sparsecert_8_247_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_247PosLit : pos s8_247Tab = [2,3,4,5,6,7,8,31,36,42,50,51,62,63,71,83,84,85,93,99,100,106,107,124,125,126,127,142,149,155,165,166,167,177,186,187,198,199,206,207,212,217] := by decide +kernel

theorem s8_247SeedsLit : s8_247Seeds = [[1,4,93],[1,6,36],[1,6,42],[1,6,106],[1,8,93],[1,8,186],[1,71,187],[1,71,217],[1,107,127],[1,107,207],[1,142,187]] := by decide +kernel

theorem s8_247PosLength : (pos s8_247Tab).length = 42 := by
  exact congrArg List.length s8_247PosLit

theorem s8_247RootOK : (s8_247Root.all fun i => decide (i < s8_247Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
