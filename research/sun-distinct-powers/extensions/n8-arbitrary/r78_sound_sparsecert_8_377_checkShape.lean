import r78_sound_sparsecert_8_377_base
import r78_sound_sparsecert_8_377_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_377PosLit : pos s8_377Tab = [2,3,4,5,6,7,8,48,54,55,63,64,76,77,95,96,108,126,127,128,142,151,152,162,189,190,191,192,216,227,236,252,253,254,270,283,284,302,303,315,324,330] := by
  rw [r78_posFromBag_eq _ s8_377Bag]
  change r78_posFromBag 377 (SeedChecker.ratioBag 8 377) = [2,3,4,5,6,7,8,48,54,55,63,64,76,77,95,96,108,126,127,128,142,151,152,162,189,190,191,192,216,227,236,252,253,254,270,283,284,302,303,315,324,330]
  rw [s8_377BagList]
  decide +kernel

theorem s8_377SeedsLit : s8_377Seeds = [[1,6,48],[1,6,330],[1,7,142],[1,7,162],[1,7,236],[1,7,270],[1,8,64],[1,8,162],[1,8,270]] := by decide +kernel

theorem s8_377PosLength : (pos s8_377Tab).length = 42 := by
  exact congrArg List.length s8_377PosLit

theorem s8_377RootOK : (s8_377Root.all fun i => decide (i < s8_377Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
