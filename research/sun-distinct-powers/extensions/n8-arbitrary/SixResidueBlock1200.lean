import SixCandidateProductData
namespace SunDistinctPowers.EightLocal
private def eligible : List ℕ := [1207, 1219, 1241, 1243, 1247, 1261, 1271, 1273]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem guard : sixGuardBlock eligible 1200 97 = true := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem six_residue_block_1200 {d : ℕ} (h₀ : 1200 ≤ d) (h₁ : d < 1297)
    (he : eligibleSixModulus d = true) :
    d ∈ sixCompositeCandidates ∨ (sixProductData.map fun a => a%d).Nodup := by
  have hm := six_mem_guard_block guard h₀ (by omega : d<1200+97) he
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
#print axioms six_residue_block_1200
end SunDistinctPowers.EightLocal
