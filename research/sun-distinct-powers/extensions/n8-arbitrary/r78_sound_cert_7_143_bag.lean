import r78_sound_cert_7_143_baglist
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_143Bag : r78_tabBagOK s7_143Tab = true := by
  change (List.range 143).all (fun r => at0 s7_143Tab.sc r == (SeedChecker.ratioBag 7 143).count r) = true
  rw [s7_143BagList]
  decide +kernel
#print axioms s7_143Bag
end SunDistinctPowers.EightLocal.R78
