import r78_sound_sparsecert_7_209_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_209Bag : r78_tabBagOK s7_209Tab = true := by
  change (List.range 209).all (fun r => at0 s7_209Tab.sc r == (SeedChecker.ratioBag 7 209).count r) = true
  rw [s7_209BagList]
  decide +kernel
#print axioms s7_209Bag
end SunDistinctPowers.EightLocal.R78
