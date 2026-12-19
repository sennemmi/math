import r78_sound_packcert_7_247_node0
import r78_sound_packcert_7_247_node2
import r78_sound_sparsecert_7_247_baglist
import r78_sound_sparsecert_7_247_bag
import r78_sound_sparsecert_7_247_iv
import r78_sound_sparsecert_7_247_range0
import r78_sound_sparsecert_7_247_range80
import r78_sound_sparsecert_7_247_range160
import r78_sound_sparsecert_7_247_range240
import r78_sound_sparsecert_7_247_poslit
import r78_sound_sparsecert_7_247_seedslit
import r78_sound_sparsecert_7_247_poslength
import r78_sound_sparsecert_7_247_rootok
import r78_sound_sparsecert_7_247_tri0
import r78_sound_sparsecert_7_247_tri8
import r78_sound_sparsecert_7_247_tri16
import r78_sound_sparsecert_7_247_tri24
import r78_sound_sparsecert_7_247_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_247LocalAll (i : Nat) (hi : i < s7_247Nodes.size) :
    r78_exceptBoundOK s7_247Tab s7_247Nodes[i]! s7_247Cuts[i]! = true ∧
    r78_scalarLinks s7_247Nodes i = true ∧
    (∀ y < s7_247Tab.d, y ∉ s7_247Nodes[i]!.vs.toFinset →
      s7_247Cuts[i]! < r78_cross s7_247Tab s7_247Nodes[i]!.vs.toFinset y →
      y ∈ s7_247Nodes[i]!.ys ∨ y ∈ s7_247Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_247Nodes.size = 4 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_247PackedNode0Bound,s7_247PackedNode0Links,s7_247PackedNode0Cov⟩
  · exact ⟨s7_247PackedNode1Bound,s7_247PackedNode1Links,s7_247PackedNode1Cov⟩
  · exact ⟨s7_247PackedNode2Bound,s7_247PackedNode2Links,s7_247PackedNode2Cov⟩
  · exact ⟨s7_247PackedNode3Bound,s7_247PackedNode3Links,s7_247PackedNode3Cov⟩
theorem s7_247NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 247)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_247Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_247Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_247Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_247RootOK i hi)
  exact r78_exceptDag s7_247Tab s7_247Nodes s7_247Cuts s7_247LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
