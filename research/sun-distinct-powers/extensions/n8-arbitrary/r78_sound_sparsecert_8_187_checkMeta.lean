import r78_sound_sparsecert_8_187_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_187BagList : SeedChecker.ratioBag 8 187 = [94,125,47,75,156,107,117,2,63,94,150,125,27,47,3,95,141,38,94,134,164,4,2,126,113,63,54,94,5,96,64,48,32,161,24,6,3,2,95,76,81,141,7,97,127,142,151,157,71,8,4,65,2,39,126,108] := by decide +kernel
#print axioms s8_187BagList

theorem s8_187Bag : r78_tabBagOK s8_187Tab = true := by
  change (List.range 187).all (fun r => at0 s8_187Tab.sc r == (SeedChecker.ratioBag 8 187).count r) = true
  rw [s8_187BagList]
  decide +kernel
#print axioms s8_187Bag

theorem s8_187IV : r78_ivOK s8_187Tab = true := by decide +kernel
#print axioms s8_187IV
end SunDistinctPowers.EightLocal.R78
