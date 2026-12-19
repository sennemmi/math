import r78_sound_sparsecert_7_247_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_247Bag : r78_tabBagOK s7_247Tab = true := by
  change (List.range 247).all (fun r => at0 s7_247Tab.sc r == (SeedChecker.ratioBag 7 247).count r) = true
  rw [s7_247BagList]
  decide +kernel
#print axioms s7_247Bag
end SunDistinctPowers.EightLocal.R78
