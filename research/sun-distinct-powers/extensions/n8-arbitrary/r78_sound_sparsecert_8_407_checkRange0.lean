import r78_sound_sparsecert_8_407_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_407Range0 : tabRange s8_407Tab 0 80 = true := by decide +kernel

theorem s8_407Range80 : tabRange s8_407Tab 80 80 = true := by decide +kernel

theorem s8_407Range160 : tabRange s8_407Tab 160 80 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
