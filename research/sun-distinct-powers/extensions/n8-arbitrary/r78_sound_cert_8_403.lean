import r78_sound_packcert_8_403_node0
import r78_sound_sparsecert_8_403_checkMeta
import r78_sound_sparsecert_8_403_checkRange0
import r78_sound_sparsecert_8_403_checkRange3
import r78_sound_sparsecert_8_403_checkShape
import r78_sound_sparsecert_8_403_checkTriangles0
import r78_sound_sparsecert_8_403_checkTriangles2
import r78_sound_sparsecert_8_403_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_403LocalAll (i : Nat) (hi : i < s8_403Nodes.size) :
    r78_exceptBoundOK s8_403Tab s8_403Nodes[i]! s8_403Cuts[i]! = true ∧
    r78_scalarLinks s8_403Nodes i = true ∧
    (∀ y < s8_403Tab.d, y ∉ s8_403Nodes[i]!.vs.toFinset →
      s8_403Cuts[i]! < r78_cross s8_403Tab s8_403Nodes[i]!.vs.toFinset y →
      y ∈ s8_403Nodes[i]!.ys ∨ y ∈ s8_403Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_403Nodes.size = 3 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_403PackedNode0Bound,s8_403PackedNode0Links,s8_403PackedNode0Cov⟩
  · exact ⟨s8_403PackedNode1Bound,s8_403PackedNode1Links,s8_403PackedNode1Cov⟩
  · exact ⟨s8_403PackedNode2Bound,s8_403PackedNode2Links,s8_403PackedNode2Cov⟩
theorem s8_403NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 403)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_403Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_403Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_403Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_403RootOK i hi)
  exact r78_exceptDag s8_403Tab s8_403Nodes s8_403Cuts s8_403LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
