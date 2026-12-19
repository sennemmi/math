import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [121, 143, 169, 187]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 100 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_100 {d : ℕ} (h₀ : 100 ≤ d) (h₁ : d < 200)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<100+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · left; decide
  · left; decide
  · left; decide
  · left; decide
#print axioms six_residue_block_100
end SunDistinctPowers.EightLocal
