import r78_sound_sparsecert_7_319_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_319RootOK : (s7_319Root.all fun i => decide (i < s7_319Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
