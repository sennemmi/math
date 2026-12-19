import r78_sound_sparsecert_7_341_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_341Bag : r78_tabBagOK s7_341Tab = true := by
  change (List.range 341).all (fun r => at0 s7_341Tab.sc r == (SeedChecker.ratioBag 7 341).count r) = true
  rw [s7_341BagList]
  decide +kernel
#print axioms s7_341Bag
end SunDistinctPowers.EightLocal.R78
