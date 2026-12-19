import r78_sound_sparsecert_8_341_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_341BagList : SeedChecker.ratioBag 8 341 = [171,114,256,273,57,195,128,2,228,171,205,114,49,256,3,172,86,137,171,244,43,4,2,115,69,228,98,171,5,173,229,257,285,293,299,6,3,2,172,274,147,86,7,174,116,87,206,58,214,8,4,230,2,138,115,196] := by decide +kernel
#print axioms s8_341BagList

theorem s8_341Bag : r78_tabBagOK s8_341Tab = true := by
  change (List.range 341).all (fun r => at0 s8_341Tab.sc r == (SeedChecker.ratioBag 8 341).count r) = true
  rw [s8_341BagList]
  decide +kernel
#print axioms s8_341Bag

theorem s8_341IV : r78_ivOK s8_341Tab = true := by decide +kernel
#print axioms s8_341IV
end SunDistinctPowers.EightLocal.R78
