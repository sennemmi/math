import r78_sound_sparsecert_8_407_base
import r78_sound_sparsecert_8_407_checkRange0
import r78_sound_sparsecert_8_407_checkRange3
import r78_sound_metaChunk
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_407BagList : SeedChecker.ratioBag 8 407 = [204,136,102,163,68,349,51,2,272,204,326,136,291,102,3,205,306,82,204,233,153,4,2,137,245,272,175,204,5,206,273,103,340,117,255,6,3,2,205,164,59,306,7,207,138,307,327,69,357,8,4,274,2,83,137,350] := by decide +kernel
#print axioms s8_407BagList

private def s8_407BagData : List Nat := [204,136,102,163,68,349,51,2,272,204,326,136,291,102,3,205,306,82,204,233,153,4,2,137,245,272,175,204,5,206,273,103,340,117,255,6,3,2,205,164,59,306,7,207,138,307,327,69,357,8,4,274,2,83,137,350]

private theorem s8_407BagChunk0 : r78_tabBagChunk s8_407Tab s8_407BagData 0 48 = true := by decide +kernel
private theorem s8_407BagChunk48 : r78_tabBagChunk s8_407Tab s8_407BagData 48 48 = true := by decide +kernel
private theorem s8_407BagChunk96 : r78_tabBagChunk s8_407Tab s8_407BagData 96 48 = true := by decide +kernel
private theorem s8_407BagChunk144 : r78_tabBagChunk s8_407Tab s8_407BagData 144 48 = true := by decide +kernel
private theorem s8_407BagChunk192 : r78_tabBagChunk s8_407Tab s8_407BagData 192 48 = true := by decide +kernel
private theorem s8_407BagChunk240 : r78_tabBagChunk s8_407Tab s8_407BagData 240 48 = true := by decide +kernel
private theorem s8_407BagChunk288 : r78_tabBagChunk s8_407Tab s8_407BagData 288 48 = true := by decide +kernel
private theorem s8_407BagChunk336 : r78_tabBagChunk s8_407Tab s8_407BagData 336 48 = true := by decide +kernel
private theorem s8_407BagChunk384 : r78_tabBagChunk s8_407Tab s8_407BagData 384 23 = true := by decide +kernel

theorem s8_407Bag : r78_tabBagOK s8_407Tab = true := by
  apply r78_tabBagOK_of_values s8_407Tab s8_407BagData s8_407BagList
  intro r hr
  change r < 407 at hr
  by_cases h0 : r < 48
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk0 (by omega) (by omega)
  by_cases h48 : r < 96
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk48 (by omega) (by omega)
  by_cases h96 : r < 144
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk96 (by omega) (by omega)
  by_cases h144 : r < 192
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk144 (by omega) (by omega)
  by_cases h192 : r < 240
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk192 (by omega) (by omega)
  by_cases h240 : r < 288
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk240 (by omega) (by omega)
  by_cases h288 : r < 336
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk288 (by omega) (by omega)
  by_cases h336 : r < 384
  · exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk336 (by omega) (by omega)
  exact r78_tabBagChunk_spec s8_407Tab s8_407BagData s8_407BagChunk384 (by omega) (by omega)
#print axioms s8_407Bag

theorem s8_407IV : r78_ivOK s8_407Tab = true := by
  apply r78_ivOK_of_cells
  intro r hr
  change r < 407 at hr
  by_cases h0 : r < 80
  · exact cellOK_of_block s8_407Range0 (by omega) (by omega)
  by_cases h80 : r < 160
  · exact cellOK_of_block s8_407Range80 (by omega) (by omega)
  by_cases h160 : r < 240
  · exact cellOK_of_block s8_407Range160 (by omega) (by omega)
  by_cases h240 : r < 320
  · exact cellOK_of_block s8_407Range240 (by omega) (by omega)
  by_cases h320 : r < 400
  · exact cellOK_of_block s8_407Range320 (by omega) (by omega)
  exact cellOK_of_block s8_407Range400 (by omega) (by omega)
#print axioms s8_407IV
end SunDistinctPowers.EightLocal.R78
