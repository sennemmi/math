import r78_sound_sparsecert_8_341_base
import r78_sound_sparsecert_8_341_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_341PosLit : pos s8_341Tab = [2,3,4,5,6,7,8,43,49,57,58,69,86,87,98,114,115,116,128,137,138,147,171,172,173,174,195,196,205,206,214,228,229,230,244,256,257,273,274,285,293,299] := by
  rw [r78_posFromBag_eq _ s8_341Bag]
  change r78_posFromBag 341 (SeedChecker.ratioBag 8 341) = [2,3,4,5,6,7,8,43,49,57,58,69,86,87,98,114,115,116,128,137,138,147,171,172,173,174,195,196,205,206,214,228,229,230,244,256,257,273,274,285,293,299]
  rw [s8_341BagList]
  decide +kernel

theorem s8_341SeedsLit : s8_341Seeds = [[1,7,49]] := by decide +kernel

theorem s8_341PosLength : (pos s8_341Tab).length = 42 := by
  exact congrArg List.length s8_341PosLit

theorem s8_341RootOK : (s8_341Root.all fun i => decide (i < s8_341Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
