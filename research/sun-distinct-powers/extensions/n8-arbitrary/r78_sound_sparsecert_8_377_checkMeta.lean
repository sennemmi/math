import r78_sound_sparsecert_8_377_base
import r78_sound_sparsecert_8_377_checkRange0
import r78_sound_sparsecert_8_377_checkRange3
import r78_sound_metaChunk
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_377BagList : SeedChecker.ratioBag 8 377 = [189,126,283,151,63,54,330,2,252,189,302,126,108,283,3,190,95,76,189,162,236,4,2,127,227,252,216,189,5,191,253,284,315,270,142,6,3,2,190,152,324,95,7,192,128,96,303,64,48,8,4,254,2,77,127,55] := by decide +kernel
#print axioms s8_377BagList

private def s8_377BagData : List Nat := [189,126,283,151,63,54,330,2,252,189,302,126,108,283,3,190,95,76,189,162,236,4,2,127,227,252,216,189,5,191,253,284,315,270,142,6,3,2,190,152,324,95,7,192,128,96,303,64,48,8,4,254,2,77,127,55]

private theorem s8_377BagChunk0 : r78_tabBagChunk s8_377Tab s8_377BagData 0 48 = true := by decide +kernel
private theorem s8_377BagChunk48 : r78_tabBagChunk s8_377Tab s8_377BagData 48 48 = true := by decide +kernel
private theorem s8_377BagChunk96 : r78_tabBagChunk s8_377Tab s8_377BagData 96 48 = true := by decide +kernel
private theorem s8_377BagChunk144 : r78_tabBagChunk s8_377Tab s8_377BagData 144 48 = true := by decide +kernel
private theorem s8_377BagChunk192 : r78_tabBagChunk s8_377Tab s8_377BagData 192 48 = true := by decide +kernel
private theorem s8_377BagChunk240 : r78_tabBagChunk s8_377Tab s8_377BagData 240 48 = true := by decide +kernel
private theorem s8_377BagChunk288 : r78_tabBagChunk s8_377Tab s8_377BagData 288 48 = true := by decide +kernel
private theorem s8_377BagChunk336 : r78_tabBagChunk s8_377Tab s8_377BagData 336 41 = true := by decide +kernel

theorem s8_377Bag : r78_tabBagOK s8_377Tab = true := by
  apply r78_tabBagOK_of_values s8_377Tab s8_377BagData s8_377BagList
  intro r hr
  change r < 377 at hr
  by_cases h0 : r < 48
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk0 (by omega) (by omega)
  by_cases h48 : r < 96
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk48 (by omega) (by omega)
  by_cases h96 : r < 144
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk96 (by omega) (by omega)
  by_cases h144 : r < 192
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk144 (by omega) (by omega)
  by_cases h192 : r < 240
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk192 (by omega) (by omega)
  by_cases h240 : r < 288
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk240 (by omega) (by omega)
  by_cases h288 : r < 336
  · exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk288 (by omega) (by omega)
  exact r78_tabBagChunk_spec s8_377Tab s8_377BagData s8_377BagChunk336 (by omega) (by omega)
#print axioms s8_377Bag

theorem s8_377IV : r78_ivOK s8_377Tab = true := by
  apply r78_ivOK_of_cells
  intro r hr
  change r < 377 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_377Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_377Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_377Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_377Range240 (by omega) (by omega)
  exact cellOK_of_block s8_377Range320 (by omega) (by omega)
#print axioms s8_377IV
end SunDistinctPowers.EightLocal.R78
