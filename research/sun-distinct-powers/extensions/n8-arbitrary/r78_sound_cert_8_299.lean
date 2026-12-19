import r78_sound_packcert_8_299_node0
import r78_sound_packcert_8_299_node4
import r78_sound_sparsecert_8_299_checkMeta
import r78_sound_sparsecert_8_299_checkRange0
import r78_sound_sparsecert_8_299_range240
import r78_sound_sparsecert_8_299_checkShape
import r78_sound_sparsecert_8_299_checkTriangles0
import r78_sound_sparsecert_8_299_checkTriangles2
import r78_sound_sparsecert_8_299_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_299LocalAll (i : Nat) (hi : i < s8_299Nodes.size) :
    r78_exceptBoundOK s8_299Tab s8_299Nodes[i]! s8_299Cuts[i]! = true ∧
    r78_scalarLinks s8_299Nodes i = true ∧
    (∀ y < s8_299Tab.d, y ∉ s8_299Nodes[i]!.vs.toFinset →
      s8_299Cuts[i]! < r78_cross s8_299Tab s8_299Nodes[i]!.vs.toFinset y →
      y ∈ s8_299Nodes[i]!.ys ∨ y ∈ s8_299Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_299Nodes.size = 6 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_299PackedNode0Bound,s8_299PackedNode0Links,s8_299PackedNode0Cov⟩
  · exact ⟨s8_299PackedNode1Bound,s8_299PackedNode1Links,s8_299PackedNode1Cov⟩
  · exact ⟨s8_299PackedNode2Bound,s8_299PackedNode2Links,s8_299PackedNode2Cov⟩
  · exact ⟨s8_299PackedNode3Bound,s8_299PackedNode3Links,s8_299PackedNode3Cov⟩
  · exact ⟨s8_299PackedNode4Bound,s8_299PackedNode4Links,s8_299PackedNode4Cov⟩
  · exact ⟨s8_299PackedNode5Bound,s8_299PackedNode5Links,s8_299PackedNode5Cov⟩
theorem s8_299NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 299)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_299Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_299Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_299Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_299RootOK i hi)
  exact r78_exceptDag s8_299Tab s8_299Nodes s8_299Cuts s8_299LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
