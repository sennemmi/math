import r78_sound_sparsecert_8_221_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_221BagList : SeedChecker.ratioBag 8 221 = [111,74,166,177,37,158,83,2,148,111,133,74,95,166,3,112,56,89,111,32,28,4,2,75,45,148,190,111,5,113,149,167,185,127,194,6,3,2,112,178,64,56,7,114,76,57,134,38,139,8,4,150,2,90,75,159] := by decide +kernel
#print axioms s8_221BagList

theorem s8_221Bag : r78_tabBagOK s8_221Tab = true := by
  change (List.range 221).all (fun r => at0 s8_221Tab.sc r == (SeedChecker.ratioBag 8 221).count r) = true
  rw [s8_221BagList]
  decide +kernel
#print axioms s8_221Bag

theorem s8_221IV : r78_ivOK s8_221Tab = true := by decide +kernel
#print axioms s8_221IV
end SunDistinctPowers.EightLocal.R78
