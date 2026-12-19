import r78_sound_sparsecert_8_221_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_221Range0 : tabRange s8_221Tab 0 80 = true := by decide +kernel

theorem s8_221Range80 : tabRange s8_221Tab 80 80 = true := by decide +kernel

theorem s8_221Range160 : tabRange s8_221Tab 160 61 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
