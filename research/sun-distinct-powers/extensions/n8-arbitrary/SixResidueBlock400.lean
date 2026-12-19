import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [403, 407, 437, 451, 473, 481, 493]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 400 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_400 {d : ℕ} (h₀ : 400 ≤ d) (h₁ : d < 500)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<400+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; decide +kernel
  · left; decide
  · right; decide +kernel
  · left; decide
  · left; decide
  · left; decide
  · right; decide +kernel
#print axioms six_residue_block_400
end SunDistinctPowers.EightLocal
