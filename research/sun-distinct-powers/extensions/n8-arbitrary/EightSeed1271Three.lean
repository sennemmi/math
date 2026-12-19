import EightProductSeedChecker

namespace SunDistinctPowers.EightLocal.SeedChecker

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem no_product_label_1271_three : labelPairs 6 1271 3 = [] := by decide

#print axioms no_product_label_1271_three
end SunDistinctPowers.EightLocal.SeedChecker