import r78_sound_sparsecert_7_221_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_221RootOK : (s7_221Root.all fun i => decide (i < s7_221Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
