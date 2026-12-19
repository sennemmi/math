import r78_sound_sparsecert_8_187_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_187Range0 : tabRange s8_187Tab 0 80 = true := by decide +kernel

theorem s8_187Range80 : tabRange s8_187Tab 80 80 = true := by decide +kernel

theorem s8_187Range160 : tabRange s8_187Tab 160 27 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
