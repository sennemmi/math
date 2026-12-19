import r78_sound_packcert_8_391_node0
import r78_sound_sparsecert_8_391_checkMeta
import r78_sound_sparsecert_8_391_checkRange0
import r78_sound_sparsecert_8_391_checkRange3
import r78_sound_sparsecert_8_391_checkShape
import r78_sound_sparsecert_8_391_checkTriangles0
import r78_sound_sparsecert_8_391_checkTriangles2
import r78_sound_sparsecert_8_391_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_391LocalAll (i : Nat) (hi : i < s8_391Nodes.size) :
    r78_exceptBoundOK s8_391Tab s8_391Nodes[i]! s8_391Cuts[i]! = true ∧
    r78_scalarLinks s8_391Nodes i = true ∧
    (∀ y < s8_391Tab.d, y ∉ s8_391Nodes[i]!.vs.toFinset →
      s8_391Cuts[i]! < r78_cross s8_391Tab s8_391Nodes[i]!.vs.toFinset y →
      y ∈ s8_391Nodes[i]!.ys ∨ y ∈ s8_391Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_391Nodes.size = 1 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_391PackedNode0Bound,s8_391PackedNode0Links,s8_391PackedNode0Cov⟩
theorem s8_391NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 391)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_391Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_391Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_391Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_391RootOK i hi)
  exact r78_exceptDag s8_391Tab s8_391Nodes s8_391Cuts s8_391LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
