import r78_sound_sparsecert_8_391_base
import r78_sound_sparsecert_8_391_checkRange0
import r78_sound_sparsecert_8_391_checkRange3
import r78_sound_metaChunk
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_391BagList : SeedChecker.ratioBag 8 391 = [196,261,98,313,326,56,49,2,131,196,235,261,112,98,3,197,294,157,196,168,147,4,2,262,79,131,224,196,5,198,132,99,66,280,245,6,3,2,197,314,336,294,7,199,263,295,236,327,343,8,4,133,2,158,262,57] := by decide +kernel
#print axioms s8_391BagList

private def s8_391BagData : List Nat := [196,261,98,313,326,56,49,2,131,196,235,261,112,98,3,197,294,157,196,168,147,4,2,262,79,131,224,196,5,198,132,99,66,280,245,6,3,2,197,314,336,294,7,199,263,295,236,327,343,8,4,133,2,158,262,57]

private theorem s8_391BagChunk0 : r78_tabBagChunk s8_391Tab s8_391BagData 0 48 = true := by decide +kernel
private theorem s8_391BagChunk48 : r78_tabBagChunk s8_391Tab s8_391BagData 48 48 = true := by decide +kernel
private theorem s8_391BagChunk96 : r78_tabBagChunk s8_391Tab s8_391BagData 96 48 = true := by decide +kernel
private theorem s8_391BagChunk144 : r78_tabBagChunk s8_391Tab s8_391BagData 144 48 = true := by decide +kernel
private theorem s8_391BagChunk192 : r78_tabBagChunk s8_391Tab s8_391BagData 192 48 = true := by decide +kernel
private theorem s8_391BagChunk240 : r78_tabBagChunk s8_391Tab s8_391BagData 240 48 = true := by decide +kernel
private theorem s8_391BagChunk288 : r78_tabBagChunk s8_391Tab s8_391BagData 288 48 = true := by decide +kernel
private theorem s8_391BagChunk336 : r78_tabBagChunk s8_391Tab s8_391BagData 336 48 = true := by decide +kernel
private theorem s8_391BagChunk384 : r78_tabBagChunk s8_391Tab s8_391BagData 384 7 = true := by decide +kernel

theorem s8_391Bag : r78_tabBagOK s8_391Tab = true := by
  apply r78_tabBagOK_of_values s8_391Tab s8_391BagData s8_391BagList
  intro r hr
  change r < 391 at hr
  by_cases h0 : r < 48
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk0 (by omega) (by omega)
  by_cases h48 : r < 96
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk48 (by omega) (by omega)
  by_cases h96 : r < 144
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk96 (by omega) (by omega)
  by_cases h144 : r < 192
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk144 (by omega) (by omega)
  by_cases h192 : r < 240
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk192 (by omega) (by omega)
  by_cases h240 : r < 288
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk240 (by omega) (by omega)
  by_cases h288 : r < 336
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk288 (by omega) (by omega)
  by_cases h336 : r < 384
  · exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk336 (by omega) (by omega)
  exact r78_tabBagChunk_spec s8_391Tab s8_391BagData s8_391BagChunk384 (by omega) (by omega)
#print axioms s8_391Bag

theorem s8_391IV : r78_ivOK s8_391Tab = true := by
  apply r78_ivOK_of_cells
  intro r hr
  change r < 391 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_391Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_391Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_391Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_391Range240 (by omega) (by omega)
  exact cellOK_of_block s8_391Range320 (by omega) (by omega)
#print axioms s8_391IV
end SunDistinctPowers.EightLocal.R78
