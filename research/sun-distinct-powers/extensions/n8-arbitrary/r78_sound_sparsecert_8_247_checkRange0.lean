import r78_sound_sparsecert_8_247_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_247Range0 : tabRange s8_247Tab 0 80 = true := by decide +kernel

theorem s8_247Range80 : tabRange s8_247Tab 80 80 = true := by decide +kernel

theorem s8_247Range160 : tabRange s8_247Tab 160 80 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
