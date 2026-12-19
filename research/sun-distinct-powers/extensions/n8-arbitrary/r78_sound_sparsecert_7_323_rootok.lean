import r78_sound_sparsecert_7_323_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_323RootOK : (s7_323Root.all fun i => decide (i < s7_323Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
