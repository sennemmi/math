import r78_sound_sparsecert_8_209_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem s8_209Range0 : tabRange s8_209Tab 0 80 = true := by decide +kernel

theorem s8_209Range80 : tabRange s8_209Tab 80 80 = true := by decide +kernel

theorem s8_209Range160 : tabRange s8_209Tab 160 49 = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
