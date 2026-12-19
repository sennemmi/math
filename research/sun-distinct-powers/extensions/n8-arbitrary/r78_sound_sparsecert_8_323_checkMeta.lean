import r78_sound_sparsecert_8_323_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_323BagList : SeedChecker.ratioBag 8 323 = [162,108,81,194,54,277,202,2,216,162,65,108,231,81,3,163,243,259,162,185,283,4,2,109,130,216,139,162,5,164,217,82,270,93,41,6,3,2,163,195,47,243,7,165,110,244,66,55,122,8,4,218,2,260,109,278] := by decide +kernel
#print axioms s8_323BagList

theorem s8_323Bag : r78_tabBagOK s8_323Tab = true := by
  change (List.range 323).all (fun r => at0 s8_323Tab.sc r == (SeedChecker.ratioBag 8 323).count r) = true
  rw [s8_323BagList]
  decide +kernel
#print axioms s8_323Bag

theorem s8_323IV : r78_ivOK s8_323Tab = true := by decide +kernel
#print axioms s8_323IV
end SunDistinctPowers.EightLocal.R78
