import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [1003, 1007, 1027, 1037, 1067, 1073, 1079, 1081]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 1000 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_1000 {d : ℕ} (h₀ : 1000 ≤ d) (h₁ : d < 1100)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<1000+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · left; decide
  · right; decide +kernel
#print axioms six_residue_block_1000
end SunDistinctPowers.EightLocal
