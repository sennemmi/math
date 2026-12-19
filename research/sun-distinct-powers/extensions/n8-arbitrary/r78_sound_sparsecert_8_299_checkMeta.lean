import r78_sound_sparsecert_8_299_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_299BagList : SeedChecker.ratioBag 8 299 = [150,100,75,60,50,171,187,2,200,150,120,100,43,75,3,151,225,180,150,214,262,4,2,101,240,200,86,150,5,152,201,76,250,257,38,6,3,2,151,61,129,225,7,153,102,226,121,51,113,8,4,202,2,181,101,172] := by decide +kernel
#print axioms s8_299BagList

theorem s8_299Bag : r78_tabBagOK s8_299Tab = true := by
  change (List.range 299).all (fun r => at0 s8_299Tab.sc r == (SeedChecker.ratioBag 8 299).count r) = true
  rw [s8_299BagList]
  decide +kernel
#print axioms s8_299Bag

theorem s8_299IV : r78_ivOK s8_299Tab = true := by decide +kernel
#print axioms s8_299IV
end SunDistinctPowers.EightLocal.R78
