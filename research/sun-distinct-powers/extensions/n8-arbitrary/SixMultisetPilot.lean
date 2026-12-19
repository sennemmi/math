import EightMultisetChecker

namespace SunDistinctPowers.EightLocal

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Largest double-prefix shard: the three trailing entries range
over the ten nonzero residues, with repetition allowed (220 cases). -/
theorem six_multiset_mod11_largest_shard :
    checkTails 11 3 1 [1,1,1] (normalizedMatchingCheck 6 11) = true := by decide

#print axioms six_multiset_mod11_largest_shard
end SunDistinctPowers.EightLocal
