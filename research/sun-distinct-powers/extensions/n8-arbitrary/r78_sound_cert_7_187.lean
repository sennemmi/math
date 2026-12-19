import r78_sound_packcert_7_187_node0
import r78_sound_packcert_7_187_node2
import r78_sound_sparsecert_7_187_baglist
import r78_sound_sparsecert_7_187_bag
import r78_sound_sparsecert_7_187_iv
import r78_sound_sparsecert_7_187_range0
import r78_sound_sparsecert_7_187_range80
import r78_sound_sparsecert_7_187_range160
import r78_sound_sparsecert_7_187_poslit
import r78_sound_sparsecert_7_187_seedslit
import r78_sound_sparsecert_7_187_poslength
import r78_sound_sparsecert_7_187_rootok
import r78_sound_sparsecert_7_187_tri0
import r78_sound_sparsecert_7_187_tri8
import r78_sound_sparsecert_7_187_tri16
import r78_sound_sparsecert_7_187_tri24
import r78_sound_sparsecert_7_187_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_187LocalAll (i : Nat) (hi : i < s7_187Nodes.size) :
    r78_exceptBoundOK s7_187Tab s7_187Nodes[i]! s7_187Cuts[i]! = true ∧
    r78_scalarLinks s7_187Nodes i = true ∧
    (∀ y < s7_187Tab.d, y ∉ s7_187Nodes[i]!.vs.toFinset →
      s7_187Cuts[i]! < r78_cross s7_187Tab s7_187Nodes[i]!.vs.toFinset y →
      y ∈ s7_187Nodes[i]!.ys ∨ y ∈ s7_187Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_187Nodes.size = 3 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_187PackedNode0Bound,s7_187PackedNode0Links,s7_187PackedNode0Cov⟩
  · exact ⟨s7_187PackedNode1Bound,s7_187PackedNode1Links,s7_187PackedNode1Cov⟩
  · exact ⟨s7_187PackedNode2Bound,s7_187PackedNode2Links,s7_187PackedNode2Cov⟩
theorem s7_187NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 187)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_187Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_187Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_187Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_187RootOK i hi)
  exact r78_exceptDag s7_187Tab s7_187Nodes s7_187Cuts s7_187LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
