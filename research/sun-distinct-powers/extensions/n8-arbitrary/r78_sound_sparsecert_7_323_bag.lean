import r78_sound_sparsecert_7_323_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_323Bag : r78_tabBagOK s7_323Tab = true := by
  change (List.range 323).all (fun r => at0 s7_323Tab.sc r == (SeedChecker.ratioBag 7 323).count r) = true
  rw [s7_323BagList]
  decide +kernel
#print axioms s7_323Bag
end SunDistinctPowers.EightLocal.R78
