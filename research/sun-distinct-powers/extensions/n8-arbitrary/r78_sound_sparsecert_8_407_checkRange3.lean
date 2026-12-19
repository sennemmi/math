import r78_sound_sparsecert_8_407_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_407Range240 : tabRange s8_407Tab 240 80 = true := by decide +kernel

theorem s8_407Range320 : tabRange s8_407Tab 320 80 = true := by decide +kernel

theorem s8_407Range400 : tabRange s8_407Tab 400 7 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
