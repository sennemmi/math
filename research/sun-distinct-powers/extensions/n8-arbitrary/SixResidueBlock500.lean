import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [517, 527, 529, 533, 551, 559, 583, 589]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 500 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_500 {d : ℕ} (h₀ : 500 ≤ d) (h₁ : d < 600)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<500+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; decide
  · right; decide +kernel
  · left; decide
  · right; decide +kernel
  · left; decide
  · right; decide +kernel
  · right; decide +kernel
  · left; decide
#print axioms six_residue_block_500
end SunDistinctPowers.EightLocal
