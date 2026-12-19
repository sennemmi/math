import SixProductCandidateChecker

namespace SunDistinctPowers.EightLocal

set_option maxRecDepth 15000 in
set_option maxHeartbeats 2000000 in
/-- Noncandidate composite: exercises the short-product difference
list without evaluating the entire interval of possible moduli. -/
theorem six_candidate_check_289 : sixCandidateOK 289 = true := by decide

#print axioms six_candidate_check_289
end SunDistinctPowers.EightLocal
