import r78_sound_sparsecert_8_143_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_143PosLit : pos s8_143Tab = [2,3,4,5,6,7,8,18,21,24,25,29,30,36,37,41,42,48,49,50,54,58,62,72,73,74,75,82,86,87,90,96,97,98,103,108,109,115,116,120,123,126] := by decide +kernel

theorem s8_143SeedsLit : s8_143Seeds = [[1,3,18],[1,3,21],[1,3,24],[1,3,41],[1,3,62],[1,3,82],[1,3,90],[1,3,126],[1,4,24],[1,4,25],[1,4,62],[1,4,120],[1,4,126],[1,5,21],[1,5,24],[1,5,25],[1,5,30],[1,5,42],[1,5,58],[1,5,116],[1,6,21],[1,6,37],[1,6,41],[1,6,42],[1,6,62],[1,6,82],[1,6,109],[1,6,126],[1,7,37],[1,7,41],[1,7,58],[1,7,82],[1,7,90],[1,7,96],[1,7,97],[1,7,116],[1,7,120],[1,8,25],[1,8,50],[1,8,62],[1,8,97],[1,8,109],[1,8,126],[1,21,37],[1,21,74],[1,29,74],[1,29,75],[1,29,90],[1,30,42],[1,37,58],[1,75,90],[1,75,120]] := by decide +kernel

theorem s8_143PosLength : (pos s8_143Tab).length = 42 := by
  exact congrArg List.length s8_143PosLit

theorem s8_143RootOK : (s8_143Root.all fun i => decide (i < s8_143Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
