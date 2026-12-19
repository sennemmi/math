import r78_sound_packcert_7_209_node0
import r78_sound_packcert_7_209_node2
import r78_sound_packcert_7_209_node4
import r78_sound_packcert_7_209_node6
import r78_sound_packcert_7_209_node8
import r78_sound_packcert_7_209_node10
import r78_sound_packcert_7_209_node12
import r78_sound_packcert_7_209_node14
import r78_sound_sparsecert_7_209_baglist
import r78_sound_sparsecert_7_209_bag
import r78_sound_sparsecert_7_209_iv
import r78_sound_sparsecert_7_209_range0
import r78_sound_sparsecert_7_209_range80
import r78_sound_sparsecert_7_209_range160
import r78_sound_sparsecert_7_209_poslit
import r78_sound_sparsecert_7_209_seedslit
import r78_sound_sparsecert_7_209_poslength
import r78_sound_sparsecert_7_209_rootok
import r78_sound_sparsecert_7_209_tri0
import r78_sound_sparsecert_7_209_tri8
import r78_sound_sparsecert_7_209_tri16
import r78_sound_sparsecert_7_209_tri24
import r78_sound_sparsecert_7_209_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_209LocalAll (i : Nat) (hi : i < s7_209Nodes.size) :
    r78_exceptBoundOK s7_209Tab s7_209Nodes[i]! s7_209Cuts[i]! = true ∧
    r78_scalarLinks s7_209Nodes i = true ∧
    (∀ y < s7_209Tab.d, y ∉ s7_209Nodes[i]!.vs.toFinset →
      s7_209Cuts[i]! < r78_cross s7_209Tab s7_209Nodes[i]!.vs.toFinset y →
      y ∈ s7_209Nodes[i]!.ys ∨ y ∈ s7_209Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_209Nodes.size = 15 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_209PackedNode0Bound,s7_209PackedNode0Links,s7_209PackedNode0Cov⟩
  · exact ⟨s7_209PackedNode1Bound,s7_209PackedNode1Links,s7_209PackedNode1Cov⟩
  · exact ⟨s7_209PackedNode2Bound,s7_209PackedNode2Links,s7_209PackedNode2Cov⟩
  · exact ⟨s7_209PackedNode3Bound,s7_209PackedNode3Links,s7_209PackedNode3Cov⟩
  · exact ⟨s7_209PackedNode4Bound,s7_209PackedNode4Links,s7_209PackedNode4Cov⟩
  · exact ⟨s7_209PackedNode5Bound,s7_209PackedNode5Links,s7_209PackedNode5Cov⟩
  · exact ⟨s7_209PackedNode6Bound,s7_209PackedNode6Links,s7_209PackedNode6Cov⟩
  · exact ⟨s7_209PackedNode7Bound,s7_209PackedNode7Links,s7_209PackedNode7Cov⟩
  · exact ⟨s7_209PackedNode8Bound,s7_209PackedNode8Links,s7_209PackedNode8Cov⟩
  · exact ⟨s7_209PackedNode9Bound,s7_209PackedNode9Links,s7_209PackedNode9Cov⟩
  · exact ⟨s7_209PackedNode10Bound,s7_209PackedNode10Links,s7_209PackedNode10Cov⟩
  · exact ⟨s7_209PackedNode11Bound,s7_209PackedNode11Links,s7_209PackedNode11Cov⟩
  · exact ⟨s7_209PackedNode12Bound,s7_209PackedNode12Links,s7_209PackedNode12Cov⟩
  · exact ⟨s7_209PackedNode13Bound,s7_209PackedNode13Links,s7_209PackedNode13Cov⟩
  · exact ⟨s7_209PackedNode14Bound,s7_209PackedNode14Links,s7_209PackedNode14Cov⟩
theorem s7_209NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 209)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_209Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_209Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_209Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_209RootOK i hi)
  exact r78_exceptDag s7_209Tab s7_209Nodes s7_209Cuts s7_209LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
