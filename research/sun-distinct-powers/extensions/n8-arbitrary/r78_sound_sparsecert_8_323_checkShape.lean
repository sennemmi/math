import r78_sound_sparsecert_8_323_base
import r78_sound_sparsecert_8_323_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_323PosLit : pos s8_323Tab = [2,3,4,5,6,7,8,41,47,54,55,65,66,81,82,93,108,109,110,122,130,139,162,163,164,165,185,194,195,202,216,217,218,231,243,244,259,260,270,277,278,283] := by
  rw [r78_posFromBag_eq _ s8_323Bag]
  change r78_posFromBag 323 (SeedChecker.ratioBag 8 323) = [2,3,4,5,6,7,8,41,47,54,55,65,66,81,82,93,108,109,110,122,130,139,162,163,164,165,185,194,195,202,216,217,218,231,243,244,259,260,270,277,278,283]
  rw [s8_323BagList]
  decide +kernel

theorem s8_323SeedsLit : s8_323Seeds = [[1,7,93],[1,7,139],[1,41,66],[1,66,231]] := by decide +kernel

theorem s8_323PosLength : (pos s8_323Tab).length = 42 := by
  exact congrArg List.length s8_323PosLit

theorem s8_323RootOK : (s8_323Root.all fun i => decide (i < s8_323Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
