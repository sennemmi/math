import r78_sound_packcert_7_323_node0
import r78_sound_packcert_7_323_node2
import r78_sound_sparsecert_7_323_baglist
import r78_sound_sparsecert_7_323_bag
import r78_sound_sparsecert_7_323_iv
import r78_sound_sparsecert_7_323_range0
import r78_sound_sparsecert_7_323_range80
import r78_sound_sparsecert_7_323_range160
import r78_sound_sparsecert_7_323_range240
import r78_sound_sparsecert_7_323_range320
import r78_sound_sparsecert_7_323_poslit
import r78_sound_sparsecert_7_323_seedslit
import r78_sound_sparsecert_7_323_poslength
import r78_sound_sparsecert_7_323_rootok
import r78_sound_sparsecert_7_323_tri0
import r78_sound_sparsecert_7_323_tri8
import r78_sound_sparsecert_7_323_tri16
import r78_sound_sparsecert_7_323_tri24
import r78_sound_sparsecert_7_323_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_323LocalAll (i : Nat) (hi : i < s7_323Nodes.size) :
    r78_exceptBoundOK s7_323Tab s7_323Nodes[i]! s7_323Cuts[i]! = true ∧
    r78_scalarLinks s7_323Nodes i = true ∧
    (∀ y < s7_323Tab.d, y ∉ s7_323Nodes[i]!.vs.toFinset →
      s7_323Cuts[i]! < r78_cross s7_323Tab s7_323Nodes[i]!.vs.toFinset y →
      y ∈ s7_323Nodes[i]!.ys ∨ y ∈ s7_323Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_323Nodes.size = 3 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_323PackedNode0Bound,s7_323PackedNode0Links,s7_323PackedNode0Cov⟩
  · exact ⟨s7_323PackedNode1Bound,s7_323PackedNode1Links,s7_323PackedNode1Cov⟩
  · exact ⟨s7_323PackedNode2Bound,s7_323PackedNode2Links,s7_323PackedNode2Cov⟩
theorem s7_323NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 323)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_323Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_323Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_323Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_323RootOK i hi)
  exact r78_exceptDag s7_323Tab s7_323Nodes s7_323Cuts s7_323LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
