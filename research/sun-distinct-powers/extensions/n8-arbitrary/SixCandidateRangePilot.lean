import SixCandidateReduction

namespace SunDistinctPowers.EightLocal

set_option maxRecDepth 24000 in
set_option maxHeartbeats 4000000 in
theorem six_range_pilot : sixCandidateBlock 121 100 = true := by decide

#print axioms six_range_pilot
end SunDistinctPowers.EightLocal