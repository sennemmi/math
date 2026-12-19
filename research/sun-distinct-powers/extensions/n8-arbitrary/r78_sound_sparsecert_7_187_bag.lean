import r78_sound_sparsecert_7_187_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_187Bag : r78_tabBagOK s7_187Tab = true := by
  change (List.range 187).all (fun r => at0 s7_187Tab.sc r == (SeedChecker.ratioBag 7 187).count r) = true
  rw [s7_187BagList]
  decide +kernel
#print axioms s7_187Bag
end SunDistinctPowers.EightLocal.R78
