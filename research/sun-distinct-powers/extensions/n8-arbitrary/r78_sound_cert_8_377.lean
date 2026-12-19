import r78_sound_packcert_8_377_node0
import r78_sound_packcert_8_377_node4
import r78_sound_packcert_8_377_node8
import r78_sound_sparsecert_8_377_checkMeta
import r78_sound_sparsecert_8_377_checkRange0
import r78_sound_sparsecert_8_377_checkRange3
import r78_sound_sparsecert_8_377_checkShape
import r78_sound_sparsecert_8_377_checkTriangles0
import r78_sound_sparsecert_8_377_checkTriangles2
import r78_sound_sparsecert_8_377_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_377LocalAll (i : Nat) (hi : i < s8_377Nodes.size) :
    r78_exceptBoundOK s8_377Tab s8_377Nodes[i]! s8_377Cuts[i]! = true ∧
    r78_scalarLinks s8_377Nodes i = true ∧
    (∀ y < s8_377Tab.d, y ∉ s8_377Nodes[i]!.vs.toFinset →
      s8_377Cuts[i]! < r78_cross s8_377Tab s8_377Nodes[i]!.vs.toFinset y →
      y ∈ s8_377Nodes[i]!.ys ∨ y ∈ s8_377Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_377Nodes.size = 9 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_377PackedNode0Bound,s8_377PackedNode0Links,s8_377PackedNode0Cov⟩
  · exact ⟨s8_377PackedNode1Bound,s8_377PackedNode1Links,s8_377PackedNode1Cov⟩
  · exact ⟨s8_377PackedNode2Bound,s8_377PackedNode2Links,s8_377PackedNode2Cov⟩
  · exact ⟨s8_377PackedNode3Bound,s8_377PackedNode3Links,s8_377PackedNode3Cov⟩
  · exact ⟨s8_377PackedNode4Bound,s8_377PackedNode4Links,s8_377PackedNode4Cov⟩
  · exact ⟨s8_377PackedNode5Bound,s8_377PackedNode5Links,s8_377PackedNode5Cov⟩
  · exact ⟨s8_377PackedNode6Bound,s8_377PackedNode6Links,s8_377PackedNode6Cov⟩
  · exact ⟨s8_377PackedNode7Bound,s8_377PackedNode7Links,s8_377PackedNode7Cov⟩
  · exact ⟨s8_377PackedNode8Bound,s8_377PackedNode8Links,s8_377PackedNode8Cov⟩
theorem s8_377NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 377)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_377Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_377Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_377Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_377RootOK i hi)
  exact r78_exceptDag s8_377Tab s8_377Nodes s8_377Cuts s8_377LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
