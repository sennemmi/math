import r78_sound_sparsecert_8_391_base
import r78_sound_sparsecert_8_391_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_391PosLit : pos s8_391Tab = [2,3,4,5,6,7,8,49,56,57,66,79,98,99,112,131,132,133,147,157,158,168,196,197,198,199,224,235,236,245,261,262,263,280,294,295,313,314,326,327,336,343] := by
  rw [r78_posFromBag_eq _ s8_391Bag]
  change r78_posFromBag 391 (SeedChecker.ratioBag 8 391) = [2,3,4,5,6,7,8,49,56,57,66,79,98,99,112,131,132,133,147,157,158,168,196,197,198,199,224,235,236,245,261,262,263,280,294,295,313,314,326,327,336,343]
  rw [s8_391BagList]
  decide +kernel

theorem s8_391SeedsLit : s8_391Seeds = [[1,7,49]] := by decide +kernel

theorem s8_391PosLength : (pos s8_391Tab).length = 42 := by
  exact congrArg List.length s8_391PosLit

theorem s8_391RootOK : (s8_391Root.all fun i => decide (i < s8_391Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
