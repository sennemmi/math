import r78_sound_sparsecert_7_221_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_221Bag : r78_tabBagOK s7_221Tab = true := by
  change (List.range 221).all (fun r => at0 s7_221Tab.sc r == (SeedChecker.ratioBag 7 221).count r) = true
  rw [s7_221BagList]
  decide +kernel
#print axioms s7_221Bag
end SunDistinctPowers.EightLocal.R78
