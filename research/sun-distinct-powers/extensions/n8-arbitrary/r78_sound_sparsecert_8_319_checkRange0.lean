import r78_sound_sparsecert_8_319_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_319Range0 : tabRange s8_319Tab 0 80 = true := by decide +kernel

theorem s8_319Range80 : tabRange s8_319Tab 80 80 = true := by decide +kernel

theorem s8_319Range160 : tabRange s8_319Tab 160 80 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
