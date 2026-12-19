import EightCompactSeedChecker

namespace SunDistinctPowers.EightLocal.SeedChecker

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- Pilot modulus with one externally counted normalized bad seed.
A Boolean pass alone is not yet the full coverage theorem. -/
theorem six_seed_budget_671 : seedBoundOK 6 671 4 = true := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem six_seed_count_671 : (shortSeeds 6 671 4).length = 1 := by decide

#print axioms six_seed_count_671
#print axioms six_seed_budget_671
end SunDistinctPowers.EightLocal.SeedChecker
