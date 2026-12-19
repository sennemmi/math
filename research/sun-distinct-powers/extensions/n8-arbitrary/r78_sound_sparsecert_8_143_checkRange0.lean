import r78_sound_sparsecert_8_143_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_143Range0 : tabRange s8_143Tab 0 80 = true := by decide +kernel

theorem s8_143Range80 : tabRange s8_143Tab 80 63 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
