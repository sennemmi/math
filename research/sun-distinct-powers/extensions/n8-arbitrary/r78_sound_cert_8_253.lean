import r78_sound_packcert_8_253_node0
import r78_sound_packcert_8_253_node4
import r78_sound_packcert_8_253_node8
import r78_sound_packcert_8_253_node12
import r78_sound_packcert_8_253_node16
import r78_sound_packcert_8_253_node20
import r78_sound_packcert_8_253_node24
import r78_sound_packcert_8_253_node28
import r78_sound_sparsecert_8_253_baglist
import r78_sound_sparsecert_8_253_bag
import r78_sound_sparsecert_8_253_iv
import r78_sound_sparsecert_8_253_checkRange0
import r78_sound_sparsecert_8_253_range240
import r78_sound_sparsecert_8_253_poslit
import r78_sound_sparsecert_8_253_seedslit
import r78_sound_sparsecert_8_253_checkTriangles0
import r78_sound_sparsecert_8_253_tri12
import r78_sound_sparsecert_8_253_checkTriangles3
import r78_sound_sparsecert_8_253_checkTriangles6
import r78_sound_sparsecert_8_253_tri40
import r78_sound_sparsecert_8_253_checkShape
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_253LocalAll (i : Nat) (hi : i < s8_253Nodes.size) :
    r78_exceptBoundOK s8_253Tab s8_253Nodes[i]! s8_253Cuts[i]! = true ∧
    r78_scalarLinks s8_253Nodes i = true ∧
    (∀ y < s8_253Tab.d, y ∉ s8_253Nodes[i]!.vs.toFinset →
      s8_253Cuts[i]! < r78_cross s8_253Tab s8_253Nodes[i]!.vs.toFinset y →
      y ∈ s8_253Nodes[i]!.ys ∨ y ∈ s8_253Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_253Nodes.size = 30 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_253PackedNode0Bound,s8_253PackedNode0Links,s8_253PackedNode0Cov⟩
  · exact ⟨s8_253PackedNode1Bound,s8_253PackedNode1Links,s8_253PackedNode1Cov⟩
  · exact ⟨s8_253PackedNode2Bound,s8_253PackedNode2Links,s8_253PackedNode2Cov⟩
  · exact ⟨s8_253PackedNode3Bound,s8_253PackedNode3Links,s8_253PackedNode3Cov⟩
  · exact ⟨s8_253PackedNode4Bound,s8_253PackedNode4Links,s8_253PackedNode4Cov⟩
  · exact ⟨s8_253PackedNode5Bound,s8_253PackedNode5Links,s8_253PackedNode5Cov⟩
  · exact ⟨s8_253PackedNode6Bound,s8_253PackedNode6Links,s8_253PackedNode6Cov⟩
  · exact ⟨s8_253PackedNode7Bound,s8_253PackedNode7Links,s8_253PackedNode7Cov⟩
  · exact ⟨s8_253PackedNode8Bound,s8_253PackedNode8Links,s8_253PackedNode8Cov⟩
  · exact ⟨s8_253PackedNode9Bound,s8_253PackedNode9Links,s8_253PackedNode9Cov⟩
  · exact ⟨s8_253PackedNode10Bound,s8_253PackedNode10Links,s8_253PackedNode10Cov⟩
  · exact ⟨s8_253PackedNode11Bound,s8_253PackedNode11Links,s8_253PackedNode11Cov⟩
  · exact ⟨s8_253PackedNode12Bound,s8_253PackedNode12Links,s8_253PackedNode12Cov⟩
  · exact ⟨s8_253PackedNode13Bound,s8_253PackedNode13Links,s8_253PackedNode13Cov⟩
  · exact ⟨s8_253PackedNode14Bound,s8_253PackedNode14Links,s8_253PackedNode14Cov⟩
  · exact ⟨s8_253PackedNode15Bound,s8_253PackedNode15Links,s8_253PackedNode15Cov⟩
  · exact ⟨s8_253PackedNode16Bound,s8_253PackedNode16Links,s8_253PackedNode16Cov⟩
  · exact ⟨s8_253PackedNode17Bound,s8_253PackedNode17Links,s8_253PackedNode17Cov⟩
  · exact ⟨s8_253PackedNode18Bound,s8_253PackedNode18Links,s8_253PackedNode18Cov⟩
  · exact ⟨s8_253PackedNode19Bound,s8_253PackedNode19Links,s8_253PackedNode19Cov⟩
  · exact ⟨s8_253PackedNode20Bound,s8_253PackedNode20Links,s8_253PackedNode20Cov⟩
  · exact ⟨s8_253PackedNode21Bound,s8_253PackedNode21Links,s8_253PackedNode21Cov⟩
  · exact ⟨s8_253PackedNode22Bound,s8_253PackedNode22Links,s8_253PackedNode22Cov⟩
  · exact ⟨s8_253PackedNode23Bound,s8_253PackedNode23Links,s8_253PackedNode23Cov⟩
  · exact ⟨s8_253PackedNode24Bound,s8_253PackedNode24Links,s8_253PackedNode24Cov⟩
  · exact ⟨s8_253PackedNode25Bound,s8_253PackedNode25Links,s8_253PackedNode25Cov⟩
  · exact ⟨s8_253PackedNode26Bound,s8_253PackedNode26Links,s8_253PackedNode26Cov⟩
  · exact ⟨s8_253PackedNode27Bound,s8_253PackedNode27Links,s8_253PackedNode27Cov⟩
  · exact ⟨s8_253PackedNode28Bound,s8_253PackedNode28Links,s8_253PackedNode28Cov⟩
  · exact ⟨s8_253PackedNode29Bound,s8_253PackedNode29Links,s8_253PackedNode29Cov⟩
theorem s8_253NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 253)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_253Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_253Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_253Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_253RootOK i hi)
  exact r78_exceptDag s8_253Tab s8_253Nodes s8_253Cuts s8_253LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
