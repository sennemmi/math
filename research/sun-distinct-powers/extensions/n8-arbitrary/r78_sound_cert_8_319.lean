import r78_sound_packcert_8_319_node0
import r78_sound_packcert_8_319_node4
import r78_sound_sparsecert_8_319_checkMeta
import r78_sound_sparsecert_8_319_checkRange0
import r78_sound_sparsecert_8_319_range240
import r78_sound_sparsecert_8_319_checkShape
import r78_sound_sparsecert_8_319_checkTriangles0
import r78_sound_sparsecert_8_319_checkTriangles2
import r78_sound_sparsecert_8_319_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_319LocalAll (i : Nat) (hi : i < s8_319Nodes.size) :
    r78_exceptBoundOK s8_319Tab s8_319Nodes[i]! s8_319Cuts[i]! = true ∧
    r78_scalarLinks s8_319Nodes i = true ∧
    (∀ y < s8_319Tab.d, y ∉ s8_319Nodes[i]!.vs.toFinset →
      s8_319Cuts[i]! < r78_cross s8_319Tab s8_319Nodes[i]!.vs.toFinset y →
      y ∈ s8_319Nodes[i]!.ys ∨ y ∈ s8_319Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_319Nodes.size = 8 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_319PackedNode0Bound,s8_319PackedNode0Links,s8_319PackedNode0Cov⟩
  · exact ⟨s8_319PackedNode1Bound,s8_319PackedNode1Links,s8_319PackedNode1Cov⟩
  · exact ⟨s8_319PackedNode2Bound,s8_319PackedNode2Links,s8_319PackedNode2Cov⟩
  · exact ⟨s8_319PackedNode3Bound,s8_319PackedNode3Links,s8_319PackedNode3Cov⟩
  · exact ⟨s8_319PackedNode4Bound,s8_319PackedNode4Links,s8_319PackedNode4Cov⟩
  · exact ⟨s8_319PackedNode5Bound,s8_319PackedNode5Links,s8_319PackedNode5Cov⟩
  · exact ⟨s8_319PackedNode6Bound,s8_319PackedNode6Links,s8_319PackedNode6Cov⟩
  · exact ⟨s8_319PackedNode7Bound,s8_319PackedNode7Links,s8_319PackedNode7Cov⟩
theorem s8_319NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 319)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_319Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_319Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_319Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_319RootOK i hi)
  exact r78_exceptDag s8_319Tab s8_319Nodes s8_319Cuts s8_319LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
