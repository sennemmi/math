import r78_sound_sparsecert_7_341_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_341RootOK : (s7_341Root.all fun i => decide (i < s7_341Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
