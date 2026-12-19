import r78_sound_packcert_8_323_node0
import r78_sound_sparsecert_8_323_checkMeta
import r78_sound_sparsecert_8_323_checkRange0
import r78_sound_sparsecert_8_323_checkRange3
import r78_sound_sparsecert_8_323_checkShape
import r78_sound_sparsecert_8_323_checkTriangles0
import r78_sound_sparsecert_8_323_checkTriangles2
import r78_sound_sparsecert_8_323_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_323LocalAll (i : Nat) (hi : i < s8_323Nodes.size) :
    r78_exceptBoundOK s8_323Tab s8_323Nodes[i]! s8_323Cuts[i]! = true ∧
    r78_scalarLinks s8_323Nodes i = true ∧
    (∀ y < s8_323Tab.d, y ∉ s8_323Nodes[i]!.vs.toFinset →
      s8_323Cuts[i]! < r78_cross s8_323Tab s8_323Nodes[i]!.vs.toFinset y →
      y ∈ s8_323Nodes[i]!.ys ∨ y ∈ s8_323Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_323Nodes.size = 4 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_323PackedNode0Bound,s8_323PackedNode0Links,s8_323PackedNode0Cov⟩
  · exact ⟨s8_323PackedNode1Bound,s8_323PackedNode1Links,s8_323PackedNode1Cov⟩
  · exact ⟨s8_323PackedNode2Bound,s8_323PackedNode2Links,s8_323PackedNode2Cov⟩
  · exact ⟨s8_323PackedNode3Bound,s8_323PackedNode3Links,s8_323PackedNode3Cov⟩
theorem s8_323NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 323)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_323Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_323Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_323Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_323RootOK i hi)
  exact r78_exceptDag s8_323Tab s8_323Nodes s8_323Cuts s8_323LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
