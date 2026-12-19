import r78_sound_sparsecert_8_437_base
import r78_sound_sparsecert_8_437_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_437PosLit : pos s8_437Tab = [2,3,4,5,6,7,8,55,63,73,74,88,89,110,111,125,126,146,147,148,164,175,176,188,219,220,221,222,250,263,274,292,293,294,313,328,329,350,351,365,375,383] := by
  rw [r78_posFromBag_eq _ s8_437Bag]
  change r78_posFromBag 437 (SeedChecker.ratioBag 8 437) = [2,3,4,5,6,7,8,55,63,73,74,88,89,110,111,125,126,146,147,148,164,175,176,188,219,220,221,222,250,263,274,292,293,294,313,328,329,350,351,365,375,383]
  rw [s8_437BagList]
  decide +kernel

theorem s8_437SeedsLit : s8_437Seeds = [[1,55,89]] := by decide +kernel

theorem s8_437PosLength : (pos s8_437Tab).length = 42 := by
  exact congrArg List.length s8_437PosLit

theorem s8_437RootOK : (s8_437Root.all fun i => decide (i < s8_437Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
