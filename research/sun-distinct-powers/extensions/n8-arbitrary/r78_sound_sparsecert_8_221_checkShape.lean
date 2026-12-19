import r78_sound_sparsecert_8_221_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_221PosLit : pos s8_221Tab = [2,3,4,5,6,7,8,28,32,37,38,45,56,57,64,74,75,76,83,89,90,95,111,112,113,114,127,133,134,139,148,149,150,158,159,166,167,177,178,185,190,194] := by decide +kernel

theorem s8_221SeedsLit : s8_221Seeds = [[1,4,28],[1,4,32],[1,4,83],[1,4,139],[1,4,158],[1,4,194],[1,5,32],[1,5,64],[1,5,159],[1,5,190],[1,7,32],[1,7,45],[1,7,56],[1,7,64],[1,7,83],[1,7,89],[1,7,90],[1,7,159],[1,7,178],[1,7,190],[1,8,28],[1,8,57],[1,8,64],[1,8,95],[1,8,139],[1,8,167],[1,8,194],[1,32,57],[1,32,113],[1,32,114],[1,32,167],[1,38,95],[1,38,133],[1,57,89],[1,57,95],[1,95,114]] := by decide +kernel

theorem s8_221PosLength : (pos s8_221Tab).length = 42 := by
  exact congrArg List.length s8_221PosLit

theorem s8_221RootOK : (s8_221Root.all fun i => decide (i < s8_221Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
