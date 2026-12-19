import r78_sound_sparsecert_8_209_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_209PosLit : pos s8_209Tab = [2,3,4,5,6,7,8,27,30,31,35,36,42,43,53,54,60,70,71,72,79,84,85,90,105,106,107,108,120,126,127,131,140,141,142,150,157,158,168,175,180,183] := by decide +kernel

theorem s8_209SeedsLit : s8_209Seeds = [[1,4,79],[1,4,90],[1,4,131],[1,4,150],[1,5,30],[1,5,35],[1,5,180],[1,6,35],[1,7,43],[1,7,53],[1,7,79],[1,7,131],[1,7,158],[1,7,180],[1,8,53],[1,8,79],[1,8,90],[1,8,150],[1,8,158],[1,8,180],[1,27,43],[1,27,127],[1,36,60],[1,36,84],[1,36,90],[1,36,126],[1,36,127],[1,43,72],[1,43,108],[1,54,90],[1,54,126],[1,60,127],[1,60,142],[1,72,90]] := by decide +kernel

theorem s8_209PosLength : (pos s8_209Tab).length = 42 := by
  exact congrArg List.length s8_209PosLit

theorem s8_209RootOK : (s8_209Root.all fun i => decide (i < s8_209Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
