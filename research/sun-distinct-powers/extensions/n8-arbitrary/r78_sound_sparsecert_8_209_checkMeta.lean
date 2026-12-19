import r78_sound_sparsecert_8_209_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_209BagList : SeedChecker.ratioBag 8 209 = [105,70,157,42,35,30,183,2,140,105,84,70,60,157,3,106,53,126,105,90,131,4,2,71,168,140,120,105,5,107,141,158,175,150,79,6,3,2,106,43,180,53,7,108,72,54,85,36,27,8,4,142,2,127,71,31] := by decide +kernel
#print axioms s8_209BagList

theorem s8_209Bag : r78_tabBagOK s8_209Tab = true := by
  change (List.range 209).all (fun r => at0 s8_209Tab.sc r == (SeedChecker.ratioBag 8 209).count r) = true
  rw [s8_209BagList]
  decide +kernel
#print axioms s8_209Bag

theorem s8_209IV : r78_ivOK s8_209Tab = true := by decide +kernel
#print axioms s8_209IV
end SunDistinctPowers.EightLocal.R78
