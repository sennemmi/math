import r78_sound_sparsecert_8_407_base
import r78_sound_sparsecert_8_407_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_407PosLit : pos s8_407Tab = [2,3,4,5,6,7,8,51,59,68,69,82,83,102,103,117,136,137,138,153,163,164,175,204,205,206,207,233,245,255,272,273,274,291,306,307,326,327,340,349,350,357] := by
  rw [r78_posFromBag_eq _ s8_407Bag]
  change r78_posFromBag 407 (SeedChecker.ratioBag 8 407) = [2,3,4,5,6,7,8,51,59,68,69,82,83,102,103,117,136,137,138,153,163,164,175,204,205,206,207,233,245,255,272,273,274,291,306,307,326,327,340,349,350,357]
  rw [s8_407BagList]
  decide +kernel

theorem s8_407SeedsLit : s8_407Seeds = [[1,83,153],[1,83,357]] := by decide +kernel

theorem s8_407PosLength : (pos s8_407Tab).length = 42 := by
  exact congrArg List.length s8_407PosLit

theorem s8_407RootOK : (s8_407Root.all fun i => decide (i < s8_407Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
