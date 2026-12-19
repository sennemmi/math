import SixCandidateDifferencesData
namespace SunDistinctPowers.EightLocal
set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem sixFastCandidate100 : fastCandidateBlock sixDifferencesData 100 100 = true :=
  by decide +kernel
#print axioms sixFastCandidate100
end SunDistinctPowers.EightLocal
