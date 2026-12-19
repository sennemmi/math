import r78_sound_sparsecert_8_437_base
import r78_sound_sparsecert_8_437_checkRange0
import r78_sound_sparsecert_8_437_checkRange3
import r78_sound_metaChunk
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_437BagList : SeedChecker.ratioBag 8 437 = [219,146,328,175,73,125,164,2,292,219,350,146,250,328,3,220,110,88,219,375,55,4,2,147,263,292,63,219,5,221,293,329,365,188,383,6,3,2,220,176,313,110,7,222,148,111,351,74,274,8,4,294,2,89,147,126] := by decide +kernel
#print axioms s8_437BagList

private def s8_437BagData : List Nat := [219,146,328,175,73,125,164,2,292,219,350,146,250,328,3,220,110,88,219,375,55,4,2,147,263,292,63,219,5,221,293,329,365,188,383,6,3,2,220,176,313,110,7,222,148,111,351,74,274,8,4,294,2,89,147,126]

private theorem s8_437BagChunk0 : r78_tabBagChunk s8_437Tab s8_437BagData 0 48 = true := by decide +kernel
private theorem s8_437BagChunk48 : r78_tabBagChunk s8_437Tab s8_437BagData 48 48 = true := by decide +kernel
private theorem s8_437BagChunk96 : r78_tabBagChunk s8_437Tab s8_437BagData 96 48 = true := by decide +kernel
private theorem s8_437BagChunk144 : r78_tabBagChunk s8_437Tab s8_437BagData 144 48 = true := by decide +kernel
private theorem s8_437BagChunk192 : r78_tabBagChunk s8_437Tab s8_437BagData 192 48 = true := by decide +kernel
private theorem s8_437BagChunk240 : r78_tabBagChunk s8_437Tab s8_437BagData 240 48 = true := by decide +kernel
private theorem s8_437BagChunk288 : r78_tabBagChunk s8_437Tab s8_437BagData 288 48 = true := by decide +kernel
private theorem s8_437BagChunk336 : r78_tabBagChunk s8_437Tab s8_437BagData 336 48 = true := by decide +kernel
private theorem s8_437BagChunk384 : r78_tabBagChunk s8_437Tab s8_437BagData 384 48 = true := by decide +kernel
private theorem s8_437BagChunk432 : r78_tabBagChunk s8_437Tab s8_437BagData 432 5 = true := by decide +kernel

theorem s8_437Bag : r78_tabBagOK s8_437Tab = true := by
  apply r78_tabBagOK_of_values s8_437Tab s8_437BagData s8_437BagList
  intro r hr
  change r < 437 at hr
  by_cases h0 : r < 48
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk0 (by omega) (by omega)
  by_cases h48 : r < 96
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk48 (by omega) (by omega)
  by_cases h96 : r < 144
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk96 (by omega) (by omega)
  by_cases h144 : r < 192
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk144 (by omega) (by omega)
  by_cases h192 : r < 240
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk192 (by omega) (by omega)
  by_cases h240 : r < 288
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk240 (by omega) (by omega)
  by_cases h288 : r < 336
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk288 (by omega) (by omega)
  by_cases h336 : r < 384
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk336 (by omega) (by omega)
  by_cases h384 : r < 432
  · exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk384 (by omega) (by omega)
  exact r78_tabBagChunk_spec s8_437Tab s8_437BagData s8_437BagChunk432 (by omega) (by omega)
#print axioms s8_437Bag

theorem s8_437IV : r78_ivOK s8_437Tab = true := by
  apply r78_ivOK_of_cells
  intro r hr
  change r < 437 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_437Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_437Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_437Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_437Range240 (by omega) (by omega)
  by_cases h320 : r < 400
  · exact cellOK_of_block s8_437Range320 (by omega) (by omega)
  exact cellOK_of_block s8_437Range400 (by omega) (by omega)
#print axioms s8_437IV
end SunDistinctPowers.EightLocal.R78
