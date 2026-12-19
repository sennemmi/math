import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [803, 817, 841, 851, 869, 871, 893, 899]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 800 100 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_800 {d : ℕ} (h₀ : 800 ≤ d) (h₁ : d < 900)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<800+100) he
  simp only [eligible,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · right; decide +kernel
  · left; decide
#print axioms six_residue_block_800
end SunDistinctPowers.EightLocal
