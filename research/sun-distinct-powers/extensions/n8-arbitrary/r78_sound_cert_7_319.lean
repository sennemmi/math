import r78_sound_packcert_7_319_node0
import r78_sound_packcert_7_319_node2
import r78_sound_packcert_7_319_node4
import r78_sound_sparsecert_7_319_baglist
import r78_sound_sparsecert_7_319_bag
import r78_sound_sparsecert_7_319_iv
import r78_sound_sparsecert_7_319_range0
import r78_sound_sparsecert_7_319_range80
import r78_sound_sparsecert_7_319_range160
import r78_sound_sparsecert_7_319_range240
import r78_sound_sparsecert_7_319_poslit
import r78_sound_sparsecert_7_319_seedslit
import r78_sound_sparsecert_7_319_poslength
import r78_sound_sparsecert_7_319_rootok
import r78_sound_sparsecert_7_319_tri0
import r78_sound_sparsecert_7_319_tri8
import r78_sound_sparsecert_7_319_tri16
import r78_sound_sparsecert_7_319_tri24
import r78_sound_sparsecert_7_319_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_319LocalAll (i : Nat) (hi : i < s7_319Nodes.size) :
    r78_exceptBoundOK s7_319Tab s7_319Nodes[i]! s7_319Cuts[i]! = true ∧
    r78_scalarLinks s7_319Nodes i = true ∧
    (∀ y < s7_319Tab.d, y ∉ s7_319Nodes[i]!.vs.toFinset →
      s7_319Cuts[i]! < r78_cross s7_319Tab s7_319Nodes[i]!.vs.toFinset y →
      y ∈ s7_319Nodes[i]!.ys ∨ y ∈ s7_319Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_319Nodes.size = 5 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_319PackedNode0Bound,s7_319PackedNode0Links,s7_319PackedNode0Cov⟩
  · exact ⟨s7_319PackedNode1Bound,s7_319PackedNode1Links,s7_319PackedNode1Cov⟩
  · exact ⟨s7_319PackedNode2Bound,s7_319PackedNode2Links,s7_319PackedNode2Cov⟩
  · exact ⟨s7_319PackedNode3Bound,s7_319PackedNode3Links,s7_319PackedNode3Cov⟩
  · exact ⟨s7_319PackedNode4Bound,s7_319PackedNode4Links,s7_319PackedNode4Cov⟩
theorem s7_319NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 319)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_319Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_319Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_319Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_319RootOK i hi)
  exact r78_exceptDag s7_319Tab s7_319Nodes s7_319Cuts s7_319LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
