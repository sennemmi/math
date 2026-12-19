import r78_sound_packcert_8_437_node0
import r78_sound_sparsecert_8_437_checkMeta
import r78_sound_sparsecert_8_437_checkRange0
import r78_sound_sparsecert_8_437_checkRange3
import r78_sound_sparsecert_8_437_checkShape
import r78_sound_sparsecert_8_437_checkTriangles0
import r78_sound_sparsecert_8_437_checkTriangles2
import r78_sound_sparsecert_8_437_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_437LocalAll (i : Nat) (hi : i < s8_437Nodes.size) :
    r78_exceptBoundOK s8_437Tab s8_437Nodes[i]! s8_437Cuts[i]! = true ∧
    r78_scalarLinks s8_437Nodes i = true ∧
    (∀ y < s8_437Tab.d, y ∉ s8_437Nodes[i]!.vs.toFinset →
      s8_437Cuts[i]! < r78_cross s8_437Tab s8_437Nodes[i]!.vs.toFinset y →
      y ∈ s8_437Nodes[i]!.ys ∨ y ∈ s8_437Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_437Nodes.size = 1 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_437PackedNode0Bound,s8_437PackedNode0Links,s8_437PackedNode0Cov⟩
theorem s8_437NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 437)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_437Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_437Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_437Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_437RootOK i hi)
  exact r78_exceptDag s8_437Tab s8_437Nodes s8_437Cuts s8_437LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
