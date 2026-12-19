import r78_sound_packcert_7_221_node0
import r78_sound_packcert_7_221_node2
import r78_sound_packcert_7_221_node4
import r78_sound_packcert_7_221_node6
import r78_sound_packcert_7_221_node8
import r78_sound_packcert_7_221_node10
import r78_sound_packcert_7_221_node12
import r78_sound_packcert_7_221_node14
import r78_sound_sparsecert_7_221_baglist
import r78_sound_sparsecert_7_221_bag
import r78_sound_sparsecert_7_221_iv
import r78_sound_sparsecert_7_221_range0
import r78_sound_sparsecert_7_221_range80
import r78_sound_sparsecert_7_221_range160
import r78_sound_sparsecert_7_221_poslit
import r78_sound_sparsecert_7_221_seedslit
import r78_sound_sparsecert_7_221_poslength
import r78_sound_sparsecert_7_221_rootok
import r78_sound_sparsecert_7_221_tri0
import r78_sound_sparsecert_7_221_tri8
import r78_sound_sparsecert_7_221_tri16
import r78_sound_sparsecert_7_221_tri24
import r78_sound_sparsecert_7_221_tri32
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_221LocalAll (i : Nat) (hi : i < s7_221Nodes.size) :
    r78_exceptBoundOK s7_221Tab s7_221Nodes[i]! s7_221Cuts[i]! = true ∧
    r78_scalarLinks s7_221Nodes i = true ∧
    (∀ y < s7_221Tab.d, y ∉ s7_221Nodes[i]!.vs.toFinset →
      s7_221Cuts[i]! < r78_cross s7_221Tab s7_221Nodes[i]!.vs.toFinset y →
      y ∈ s7_221Nodes[i]!.ys ∨ y ∈ s7_221Nodes[i]!.children.map Prod.fst) := by
  have hs : s7_221Nodes.size = 15 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s7_221PackedNode0Bound,s7_221PackedNode0Links,s7_221PackedNode0Cov⟩
  · exact ⟨s7_221PackedNode1Bound,s7_221PackedNode1Links,s7_221PackedNode1Cov⟩
  · exact ⟨s7_221PackedNode2Bound,s7_221PackedNode2Links,s7_221PackedNode2Cov⟩
  · exact ⟨s7_221PackedNode3Bound,s7_221PackedNode3Links,s7_221PackedNode3Cov⟩
  · exact ⟨s7_221PackedNode4Bound,s7_221PackedNode4Links,s7_221PackedNode4Cov⟩
  · exact ⟨s7_221PackedNode5Bound,s7_221PackedNode5Links,s7_221PackedNode5Cov⟩
  · exact ⟨s7_221PackedNode6Bound,s7_221PackedNode6Links,s7_221PackedNode6Cov⟩
  · exact ⟨s7_221PackedNode7Bound,s7_221PackedNode7Links,s7_221PackedNode7Cov⟩
  · exact ⟨s7_221PackedNode8Bound,s7_221PackedNode8Links,s7_221PackedNode8Cov⟩
  · exact ⟨s7_221PackedNode9Bound,s7_221PackedNode9Links,s7_221PackedNode9Cov⟩
  · exact ⟨s7_221PackedNode10Bound,s7_221PackedNode10Links,s7_221PackedNode10Cov⟩
  · exact ⟨s7_221PackedNode11Bound,s7_221PackedNode11Links,s7_221PackedNode11Cov⟩
  · exact ⟨s7_221PackedNode12Bound,s7_221PackedNode12Links,s7_221PackedNode12Cov⟩
  · exact ⟨s7_221PackedNode13Bound,s7_221PackedNode13Links,s7_221PackedNode13Cov⟩
  · exact ⟨s7_221PackedNode14Bound,s7_221PackedNode14Links,s7_221PackedNode14Cov⟩
theorem s7_221NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 221)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_221Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_221Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_221Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_221RootOK i hi)
  exact r78_exceptDag s7_221Tab s7_221Nodes s7_221Cuts s7_221LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
