import r78_sound_sparsecert_8_319_base
import r78_sound_sparsecert_8_319_checkMeta
import r78_sound_posBag
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_319PosLit : pos s8_319Tab = [2,3,4,5,6,7,8,40,46,54,64,65,80,81,92,107,108,109,120,128,129,137,160,161,162,163,183,192,193,200,213,214,215,228,229,240,241,256,266,267,274,280] := by
  rw [r78_posFromBag_eq _ s8_319Bag]
  change r78_posFromBag 319 (SeedChecker.ratioBag 8 319) = [2,3,4,5,6,7,8,40,46,54,64,65,80,81,92,107,108,109,120,128,129,137,160,161,162,163,183,192,193,200,213,214,215,228,229,240,241,256,266,267,274,280]
  rw [s8_319BagList]
  decide +kernel

theorem s8_319SeedsLit : s8_319Seeds = [[1,5,40],[1,7,46],[1,7,92],[1,7,229],[1,7,274],[1,46,163],[1,46,241],[1,92,163]] := by decide +kernel

theorem s8_319PosLength : (pos s8_319Tab).length = 42 := by
  exact congrArg List.length s8_319PosLit

theorem s8_319RootOK : (s8_319Root.all fun i => decide (i < s8_319Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
