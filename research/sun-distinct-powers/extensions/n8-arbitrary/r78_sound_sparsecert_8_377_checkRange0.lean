import r78_sound_sparsecert_8_377_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_377Range0 : tabRange s8_377Tab 0 80 = true := by decide +kernel

theorem s8_377Range80 : tabRange s8_377Tab 80 80 = true := by decide +kernel

theorem s8_377Range160 : tabRange s8_377Tab 160 80 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
