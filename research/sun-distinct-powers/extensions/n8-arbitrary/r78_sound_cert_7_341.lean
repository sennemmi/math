import r78_sound_packcert_7_341_node0
import r78_sound_sparsecert_7_341_baglist
import r78_sound_sparsecert_7_341_bag
import r78_sound_sparsecert_7_341_iv
import r78_sound_sparsecert_7_341_range0
import r78_sound_sparsecert_7_341_range80
import r78_sound_sparsecert_7_341_range160
import r78_sound_sparsecert_7_341_range240
import r78_sound_sparsecert_7_341_range320
import r78_sound_sparsecert_7_341_poslit
import r78_sound_sparsecert_7_341_seedslit
import r78_sound_sparsecert_7_341_poslength
import r78_sound_sparsecert_7_341_rootok
import r78_sound_sparsecert_7_341_tri0
import r78_sound_sparsecert_7_341_tri8
import r78_sound_sparsecert_7_341_tri16
import r78_sound_sparsecert_7_341_tri24
import r78_sound_sparsecert_7_341_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_341LocalAll (i : Nat) (hi : i < s7_341Nodes.size) :
    r78_exceptBoundOK s7_341Tab s7_341Nodes[i]! s7_341Cuts[i]! = true ∧
    r78_scalarLinks s7_341Nodes i = true ∧
    (∀ y < s7_341Tab.d, y ∉ s7_341Nodes[i]!.vs.toFinset →
      s7_341Cuts[i]! < r78_cross s7_341Tab s7_341Nodes[i]!.vs.toFinset y →
      y ∈ s7_341Nodes[i]!.ys ∨ y ∈ s7_341Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_341Nodes.size = 1 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_341PackedNode0Bound,s7_341PackedNode0Links,s7_341PackedNode0Cov⟩
theorem s7_341NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 341)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_341Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_341Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_341Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_341RootOK i hi)
  exact r78_exceptDag s7_341Tab s7_341Nodes s7_341Cuts s7_341LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
