import r78_sound_sparsecert_7_319_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_319Bag : r78_tabBagOK s7_319Tab = true := by
  change (List.range 319).all (fun r => at0 s7_319Tab.sc r == (SeedChecker.ratioBag 7 319).count r) = true
  rw [s7_319BagList]
  decide +kernel
#print axioms s7_319Bag
end SunDistinctPowers.EightLocal.R78
