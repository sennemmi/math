import r78_sound_packcert_8_247_node0
import r78_sound_packcert_8_247_node4
import r78_sound_packcert_8_247_node8
import r78_sound_packcert_8_247_node12
import r78_sound_packcert_8_247_node16
import r78_sound_packcert_8_247_node20
import r78_sound_packcert_8_247_node24
import r78_sound_sparsecert_8_247_baglist
import r78_sound_sparsecert_8_247_bag
import r78_sound_sparsecert_8_247_iv
import r78_sound_sparsecert_8_247_checkRange0
import r78_sound_sparsecert_8_247_range240
import r78_sound_sparsecert_8_247_checkShape
import r78_sound_sparsecert_8_247_checkTriangles0
import r78_sound_sparsecert_8_247_checkTriangles3
import r78_sound_sparsecert_8_247_checkTriangles6
import r78_sound_sparsecert_8_247_checkTriangles9
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_247LocalAll (i : Nat) (hi : i < s8_247Nodes.size) :
    r78_exceptBoundOK s8_247Tab s8_247Nodes[i]! s8_247Cuts[i]! = true ∧
    r78_scalarLinks s8_247Nodes i = true ∧
    (∀ y < s8_247Tab.d, y ∉ s8_247Nodes[i]!.vs.toFinset →
      s8_247Cuts[i]! < r78_cross s8_247Tab s8_247Nodes[i]!.vs.toFinset y →
      y ∈ s8_247Nodes[i]!.ys ∨ y ∈ s8_247Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_247Nodes.size = 27 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_247PackedNode0Bound,s8_247PackedNode0Links,s8_247PackedNode0Cov⟩
  · exact ⟨s8_247PackedNode1Bound,s8_247PackedNode1Links,s8_247PackedNode1Cov⟩
  · exact ⟨s8_247PackedNode2Bound,s8_247PackedNode2Links,s8_247PackedNode2Cov⟩
  · exact ⟨s8_247PackedNode3Bound,s8_247PackedNode3Links,s8_247PackedNode3Cov⟩
  · exact ⟨s8_247PackedNode4Bound,s8_247PackedNode4Links,s8_247PackedNode4Cov⟩
  · exact ⟨s8_247PackedNode5Bound,s8_247PackedNode5Links,s8_247PackedNode5Cov⟩
  · exact ⟨s8_247PackedNode6Bound,s8_247PackedNode6Links,s8_247PackedNode6Cov⟩
  · exact ⟨s8_247PackedNode7Bound,s8_247PackedNode7Links,s8_247PackedNode7Cov⟩
  · exact ⟨s8_247PackedNode8Bound,s8_247PackedNode8Links,s8_247PackedNode8Cov⟩
  · exact ⟨s8_247PackedNode9Bound,s8_247PackedNode9Links,s8_247PackedNode9Cov⟩
  · exact ⟨s8_247PackedNode10Bound,s8_247PackedNode10Links,s8_247PackedNode10Cov⟩
  · exact ⟨s8_247PackedNode11Bound,s8_247PackedNode11Links,s8_247PackedNode11Cov⟩
  · exact ⟨s8_247PackedNode12Bound,s8_247PackedNode12Links,s8_247PackedNode12Cov⟩
  · exact ⟨s8_247PackedNode13Bound,s8_247PackedNode13Links,s8_247PackedNode13Cov⟩
  · exact ⟨s8_247PackedNode14Bound,s8_247PackedNode14Links,s8_247PackedNode14Cov⟩
  · exact ⟨s8_247PackedNode15Bound,s8_247PackedNode15Links,s8_247PackedNode15Cov⟩
  · exact ⟨s8_247PackedNode16Bound,s8_247PackedNode16Links,s8_247PackedNode16Cov⟩
  · exact ⟨s8_247PackedNode17Bound,s8_247PackedNode17Links,s8_247PackedNode17Cov⟩
  · exact ⟨s8_247PackedNode18Bound,s8_247PackedNode18Links,s8_247PackedNode18Cov⟩
  · exact ⟨s8_247PackedNode19Bound,s8_247PackedNode19Links,s8_247PackedNode19Cov⟩
  · exact ⟨s8_247PackedNode20Bound,s8_247PackedNode20Links,s8_247PackedNode20Cov⟩
  · exact ⟨s8_247PackedNode21Bound,s8_247PackedNode21Links,s8_247PackedNode21Cov⟩
  · exact ⟨s8_247PackedNode22Bound,s8_247PackedNode22Links,s8_247PackedNode22Cov⟩
  · exact ⟨s8_247PackedNode23Bound,s8_247PackedNode23Links,s8_247PackedNode23Cov⟩
  · exact ⟨s8_247PackedNode24Bound,s8_247PackedNode24Links,s8_247PackedNode24Cov⟩
  · exact ⟨s8_247PackedNode25Bound,s8_247PackedNode25Links,s8_247PackedNode25Cov⟩
  · exact ⟨s8_247PackedNode26Bound,s8_247PackedNode26Links,s8_247PackedNode26Cov⟩
theorem s8_247NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 247)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_247Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_247Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_247Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_247RootOK i hi)
  exact r78_exceptDag s8_247Tab s8_247Nodes s8_247Cuts s8_247LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
