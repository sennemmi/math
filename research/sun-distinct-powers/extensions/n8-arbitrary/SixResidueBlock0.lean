import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := []

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 0 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_0 {d : ℕ} (h₀ : 0 ≤ d) (h₁ : d < 100)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<0+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm

#print axioms six_residue_block_0
end SunDistinctPowers.EightLocal
