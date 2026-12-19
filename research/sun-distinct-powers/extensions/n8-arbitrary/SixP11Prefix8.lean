import EightMultisetChecker

namespace SunDistinctPowers.EightLocal
set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem six_p11_prefix_8 (b : Fin 11) (h : (8 : Fin 11) ≤ b) :
    checkTails 11 3 b.val [b.val,8,1] (normalizedMatchingCheck 6 11) = true := by
  fin_cases b
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (0 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (1 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (2 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (3 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (4 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (5 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (6 : Fin 11)) h).elim
  · exact ((by decide : ¬ (8 : Fin 11) ≤ (7 : Fin 11)) h).elim
  · decide
  · decide
  · decide

#print axioms six_p11_prefix_8
end SunDistinctPowers.EightLocal
