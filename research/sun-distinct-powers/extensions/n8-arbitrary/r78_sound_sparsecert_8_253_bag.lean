import r78_sound_sparsecert_8_253_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_253Bag : r78_tabBagOK s8_253Tab = true := by
  change (List.range 253).all (fun r => at0 s8_253Tab.sc r == (SeedChecker.ratioBag 8 253).count r) = true
  rw [s8_253BagList]
  decide +kernel
#print axioms s8_253Bag
end SunDistinctPowers.EightLocal.R78
