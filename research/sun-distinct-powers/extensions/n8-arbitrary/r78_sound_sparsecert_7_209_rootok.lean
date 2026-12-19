import r78_sound_sparsecert_7_209_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_209RootOK : (s7_209Root.all fun i => decide (i < s7_209Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
