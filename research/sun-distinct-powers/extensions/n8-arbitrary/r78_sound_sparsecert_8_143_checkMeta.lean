import r78_sound_sparsecert_8_143_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_143BagList : SeedChecker.ratioBag 8 143 = [72,48,36,86,24,41,18,2,96,72,29,48,82,36,3,73,108,115,72,123,54,4,2,49,58,96,21,72,5,74,97,37,120,62,90,6,3,2,73,87,103,108,7,75,50,109,30,25,126,8,4,98,2,116,49,42] := by decide +kernel
#print axioms s8_143BagList

theorem s8_143Bag : r78_tabBagOK s8_143Tab = true := by
  change (List.range 143).all (fun r => at0 s8_143Tab.sc r == (SeedChecker.ratioBag 8 143).count r) = true
  rw [s8_143BagList]
  decide +kernel
#print axioms s8_143Bag

theorem s8_143IV : r78_ivOK s8_143Tab = true := by decide +kernel
#print axioms s8_143IV
end SunDistinctPowers.EightLocal.R78
