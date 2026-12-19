import r78_sound_packcert_8_407_node0
import r78_sound_sparsecert_8_407_checkMeta
import r78_sound_sparsecert_8_407_checkRange0
import r78_sound_sparsecert_8_407_checkRange3
import r78_sound_sparsecert_8_407_checkShape
import r78_sound_sparsecert_8_407_checkTriangles0
import r78_sound_sparsecert_8_407_checkTriangles2
import r78_sound_sparsecert_8_407_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_407LocalAll (i : Nat) (hi : i < s8_407Nodes.size) :
    r78_exceptBoundOK s8_407Tab s8_407Nodes[i]! s8_407Cuts[i]! = true ∧
    r78_scalarLinks s8_407Nodes i = true ∧
    (∀ y < s8_407Tab.d, y ∉ s8_407Nodes[i]!.vs.toFinset →
      s8_407Cuts[i]! < r78_cross s8_407Tab s8_407Nodes[i]!.vs.toFinset y →
      y ∈ s8_407Nodes[i]!.ys ∨ y ∈ s8_407Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_407Nodes.size = 2 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_407PackedNode0Bound,s8_407PackedNode0Links,s8_407PackedNode0Cov⟩
  · exact ⟨s8_407PackedNode1Bound,s8_407PackedNode1Links,s8_407PackedNode1Cov⟩
theorem s8_407NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 407)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_407Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_407Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_407Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_407RootOK i hi)
  exact r78_exceptDag s8_407Tab s8_407Nodes s8_407Cuts s8_407LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
