import r78_sound_sparsecert_7_253_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_253Bag : r78_tabBagOK s7_253Tab = true := by
  change (List.range 253).all (fun r => at0 s7_253Tab.sc r == (SeedChecker.ratioBag 7 253).count r) = true
  rw [s7_253BagList]
  decide +kernel
#print axioms s7_253Bag
end SunDistinctPowers.EightLocal.R78
