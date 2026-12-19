import r78_sound_sparsecert_8_319_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_319BagList : SeedChecker.ratioBag 8 319 = [160,213,80,64,266,228,40,2,107,160,128,213,137,80,3,161,240,192,160,46,120,4,2,214,256,107,274,160,5,162,108,81,54,183,200,6,3,2,161,65,92,240,7,163,215,241,129,267,280,8,4,109,2,193,214,229] := by decide +kernel
#print axioms s8_319BagList

theorem s8_319Bag : r78_tabBagOK s8_319Tab = true := by
  change (List.range 319).all (fun r => at0 s8_319Tab.sc r == (SeedChecker.ratioBag 8 319).count r) = true
  rw [s8_319BagList]
  decide +kernel
#print axioms s8_319Bag

theorem s8_319IV : r78_ivOK s8_319Tab = true := by decide +kernel
#print axioms s8_319IV
end SunDistinctPowers.EightLocal.R78
