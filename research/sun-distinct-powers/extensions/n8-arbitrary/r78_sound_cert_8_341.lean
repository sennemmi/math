import r78_sound_packcert_8_341_node0
import r78_sound_sparsecert_8_341_checkMeta
import r78_sound_sparsecert_8_341_checkRange0
import r78_sound_sparsecert_8_341_checkRange3
import r78_sound_sparsecert_8_341_checkShape
import r78_sound_sparsecert_8_341_checkTriangles0
import r78_sound_sparsecert_8_341_checkTriangles2
import r78_sound_sparsecert_8_341_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_341LocalAll (i : Nat) (hi : i < s8_341Nodes.size) :
    r78_exceptBoundOK s8_341Tab s8_341Nodes[i]! s8_341Cuts[i]! = true ∧
    r78_scalarLinks s8_341Nodes i = true ∧
    (∀ y < s8_341Tab.d, y ∉ s8_341Nodes[i]!.vs.toFinset →
      s8_341Cuts[i]! < r78_cross s8_341Tab s8_341Nodes[i]!.vs.toFinset y →
      y ∈ s8_341Nodes[i]!.ys ∨ y ∈ s8_341Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_341Nodes.size = 1 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_341PackedNode0Bound,s8_341PackedNode0Links,s8_341PackedNode0Cov⟩
theorem s8_341NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 341)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_341Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_341Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_341Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_341RootOK i hi)
  exact r78_exceptDag s8_341Tab s8_341Nodes s8_341Cuts s8_341LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
