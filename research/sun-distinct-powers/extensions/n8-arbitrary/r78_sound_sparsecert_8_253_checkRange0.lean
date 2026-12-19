import r78_sound_sparsecert_8_253_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_253Range0 : tabRange s8_253Tab 0 80 = true := by decide +kernel

theorem s8_253Range80 : tabRange s8_253Tab 80 80 = true := by decide +kernel

theorem s8_253Range160 : tabRange s8_253Tab 160 80 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
