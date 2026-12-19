import r78_sound_cert_7_143_base
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_143RootOK : (s7_143Root.all fun i => decide (i < s7_143Nodes.size)) = true := by decide +kernel
end SunDistinctPowers.EightLocal.R78
