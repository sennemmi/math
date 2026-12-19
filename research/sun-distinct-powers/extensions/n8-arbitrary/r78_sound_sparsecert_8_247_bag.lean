import r78_sound_sparsecert_8_247_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_247Bag : r78_tabBagOK s8_247Tab = true := by
  change (List.range 247).all (fun r => at0 s8_247Tab.sc r == (SeedChecker.ratioBag 8 247).count r) = true
  rw [s8_247BagList]
  decide +kernel
#print axioms s8_247Bag
end SunDistinctPowers.EightLocal.R78
