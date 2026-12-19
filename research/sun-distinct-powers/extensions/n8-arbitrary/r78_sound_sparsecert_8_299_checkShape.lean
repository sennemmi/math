import r78_sound_sparsecert_8_299_base
import r78_sound_sparsecert_8_299_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_299PosLit : pos s8_299Tab = [2,3,4,5,6,7,8,38,43,50,51,60,61,75,76,86,100,101,102,113,120,121,129,150,151,152,153,171,172,180,181,187,200,201,202,214,225,226,240,250,257,262] := by
  rw [r78_posFromBag_eq _ s8_299Bag]
  change r78_posFromBag 299 (SeedChecker.ratioBag 8 299) = [2,3,4,5,6,7,8,38,43,50,51,60,61,75,76,86,100,101,102,113,120,121,129,150,151,152,153,171,172,180,181,187,200,201,202,214,225,226,240,250,257,262]
  rw [s8_299BagList]
  decide +kernel

theorem s8_299SeedsLit : s8_299Seeds = [[1,5,113],[1,5,262],[1,8,113],[1,8,121],[1,8,180],[1,8,262]] := by decide +kernel

theorem s8_299PosLength : (pos s8_299Tab).length = 42 := by
  exact congrArg List.length s8_299PosLit

theorem s8_299RootOK : (s8_299Root.all fun i => decide (i < s8_299Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
