import r78_sound_sparsecert_7_253_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_253RootOK : (s7_253Root.all fun i => decide (i < s7_253Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
