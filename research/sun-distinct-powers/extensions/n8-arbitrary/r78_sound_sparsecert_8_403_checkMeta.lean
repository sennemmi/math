import r78_sound_sparsecert_8_403_base
import r78_sound_sparsecert_8_403_checkRange0
import r78_sound_sparsecert_8_403_checkRange3
import r78_sound_metaChunk
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_403BagList : SeedChecker.ratioBag 8 403 = [202,269,101,242,336,288,252,2,135,202,81,269,173,101,3,203,303,323,202,58,353,4,2,270,162,135,346,202,5,204,136,102,68,231,51,6,3,2,203,243,116,303,7,205,271,304,82,337,152,8,4,137,2,324,270,289] := by decide +kernel
#print axioms s8_403BagList

private def s8_403BagData : List Nat := [202,269,101,242,336,288,252,2,135,202,81,269,173,101,3,203,303,323,202,58,353,4,2,270,162,135,346,202,5,204,136,102,68,231,51,6,3,2,203,243,116,303,7,205,271,304,82,337,152,8,4,137,2,324,270,289]

private theorem s8_403BagChunk0 : r78_tabBagChunk s8_403Tab s8_403BagData 0 48 = true := by decide +kernel
private theorem s8_403BagChunk48 : r78_tabBagChunk s8_403Tab s8_403BagData 48 48 = true := by decide +kernel
private theorem s8_403BagChunk96 : r78_tabBagChunk s8_403Tab s8_403BagData 96 48 = true := by decide +kernel
private theorem s8_403BagChunk144 : r78_tabBagChunk s8_403Tab s8_403BagData 144 48 = true := by decide +kernel
private theorem s8_403BagChunk192 : r78_tabBagChunk s8_403Tab s8_403BagData 192 48 = true := by decide +kernel
private theorem s8_403BagChunk240 : r78_tabBagChunk s8_403Tab s8_403BagData 240 48 = true := by decide +kernel
private theorem s8_403BagChunk288 : r78_tabBagChunk s8_403Tab s8_403BagData 288 48 = true := by decide +kernel
private theorem s8_403BagChunk336 : r78_tabBagChunk s8_403Tab s8_403BagData 336 48 = true := by decide +kernel
private theorem s8_403BagChunk384 : r78_tabBagChunk s8_403Tab s8_403BagData 384 19 = true := by decide +kernel

theorem s8_403Bag : r78_tabBagOK s8_403Tab = true := by
  apply r78_tabBagOK_of_values s8_403Tab s8_403BagData s8_403BagList
  intro r hr
  change r < 403 at hr
  by_cases h0 : r < 48
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk0 (by omega) (by omega)
  by_cases h48 : r < 96
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk48 (by omega) (by omega)
  by_cases h96 : r < 144
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk96 (by omega) (by omega)
  by_cases h144 : r < 192
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk144 (by omega) (by omega)
  by_cases h192 : r < 240
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk192 (by omega) (by omega)
  by_cases h240 : r < 288
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk240 (by omega) (by omega)
  by_cases h288 : r < 336
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk288 (by omega) (by omega)
  by_cases h336 : r < 384
  · exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk336 (by omega) (by omega)
  exact r78_tabBagChunk_spec s8_403Tab s8_403BagData s8_403BagChunk384 (by omega) (by omega)
#print axioms s8_403Bag

theorem s8_403IV : r78_ivOK s8_403Tab = true := by
  apply r78_ivOK_of_cells
  intro r hr
  change r < 403 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_403Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_403Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_403Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_403Range240 (by omega) (by omega)
  by_cases h320 : r < 400
  · exact cellOK_of_block s8_403Range320 (by omega) (by omega)
  exact cellOK_of_block s8_403Range400 (by omega) (by omega)
#print axioms s8_403IV
end SunDistinctPowers.EightLocal.R78
