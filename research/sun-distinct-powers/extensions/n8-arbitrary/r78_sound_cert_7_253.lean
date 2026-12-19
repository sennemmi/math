import r78_sound_packcert_7_253_node0
import r78_sound_sparsecert_7_253_baglist
import r78_sound_sparsecert_7_253_bag
import r78_sound_sparsecert_7_253_iv
import r78_sound_sparsecert_7_253_range0
import r78_sound_sparsecert_7_253_range80
import r78_sound_sparsecert_7_253_range160
import r78_sound_sparsecert_7_253_range240
import r78_sound_sparsecert_7_253_poslit
import r78_sound_sparsecert_7_253_seedslit
import r78_sound_sparsecert_7_253_poslength
import r78_sound_sparsecert_7_253_rootok
import r78_sound_sparsecert_7_253_tri0
import r78_sound_sparsecert_7_253_tri8
import r78_sound_sparsecert_7_253_tri16
import r78_sound_sparsecert_7_253_tri24
import r78_sound_sparsecert_7_253_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_253LocalAll (i : Nat) (hi : i < s7_253Nodes.size) :
    r78_exceptBoundOK s7_253Tab s7_253Nodes[i]! s7_253Cuts[i]! = true ∧
    r78_scalarLinks s7_253Nodes i = true ∧
    (∀ y < s7_253Tab.d, y ∉ s7_253Nodes[i]!.vs.toFinset →
      s7_253Cuts[i]! < r78_cross s7_253Tab s7_253Nodes[i]!.vs.toFinset y →
      y ∈ s7_253Nodes[i]!.ys ∨ y ∈ s7_253Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_253Nodes.size = 2 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_253PackedNode0Bound,s7_253PackedNode0Links,s7_253PackedNode0Cov⟩
  · exact ⟨s7_253PackedNode1Bound,s7_253PackedNode1Links,s7_253PackedNode1Cov⟩
theorem s7_253NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 253)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_253Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_253Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_253Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_253RootOK i hi)
  exact r78_exceptDag s7_253Tab s7_253Nodes s7_253Cuts s7_253LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
