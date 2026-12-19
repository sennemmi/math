import r78_sound_sparsecert_8_403_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_403Range240 : tabRange s8_403Tab 240 80 = true := by decide +kernel

theorem s8_403Range320 : tabRange s8_403Tab 320 80 = true := by decide +kernel

theorem s8_403Range400 : tabRange s8_403Tab 400 3 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
