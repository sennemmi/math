import r78_sound_sparsecert_8_403_base
import r78_sound_sparsecert_8_403_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_403PosLit : pos s8_403Tab = [2,3,4,5,6,7,8,51,58,68,81,82,101,102,116,135,136,137,152,162,173,202,203,204,205,231,242,243,252,269,270,271,288,289,303,304,323,324,336,337,346,353] := by
  rw [r78_posFromBag_eq _ s8_403Bag]
  change r78_posFromBag 403 (SeedChecker.ratioBag 8 403) = [2,3,4,5,6,7,8,51,58,68,81,82,101,102,116,135,136,137,152,162,173,202,203,204,205,231,242,243,252,269,270,271,288,289,303,304,323,324,336,337,346,353]
  rw [s8_403BagList]
  decide +kernel

theorem s8_403SeedsLit : s8_403Seeds = [[1,51,137],[1,51,271],[1,82,353]] := by decide +kernel

theorem s8_403PosLength : (pos s8_403Tab).length = 42 := by
  exact congrArg List.length s8_403PosLit

theorem s8_403RootOK : (s8_403Root.all fun i => decide (i < s8_403Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
