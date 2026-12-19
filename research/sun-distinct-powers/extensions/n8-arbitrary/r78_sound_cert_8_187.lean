import r78_sound_packcert_8_187_node0
import r78_sound_packcert_8_187_node4
import r78_sound_packcert_8_187_node8
import r78_sound_packcert_8_187_node12
import r78_sound_packcert_8_187_node16
import r78_sound_packcert_8_187_node20
import r78_sound_packcert_8_187_node24
import r78_sound_packcert_8_187_node28
import r78_sound_packcert_8_187_node32
import r78_sound_packcert_8_187_node36
import r78_sound_packcert_8_187_node40
import r78_sound_sparsecert_8_187_checkMeta
import r78_sound_sparsecert_8_187_checkRange0
import r78_sound_sparsecert_8_187_checkShape
import r78_sound_sparsecert_8_187_checkTriangles0
import r78_sound_sparsecert_8_187_checkTriangles2
import r78_sound_sparsecert_8_187_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_187LocalAll (i : Nat) (hi : i < s8_187Nodes.size) :
    r78_exceptBoundOK s8_187Tab s8_187Nodes[i]! s8_187Cuts[i]! = true ∧
    r78_scalarLinks s8_187Nodes i = true ∧
    (∀ y < s8_187Tab.d, y ∉ s8_187Nodes[i]!.vs.toFinset →
      s8_187Cuts[i]! < r78_cross s8_187Tab s8_187Nodes[i]!.vs.toFinset y →
      y ∈ s8_187Nodes[i]!.ys ∨ y ∈ s8_187Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_187Nodes.size = 43 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_187PackedNode0Bound,s8_187PackedNode0Links,s8_187PackedNode0Cov⟩
  · exact ⟨s8_187PackedNode1Bound,s8_187PackedNode1Links,s8_187PackedNode1Cov⟩
  · exact ⟨s8_187PackedNode2Bound,s8_187PackedNode2Links,s8_187PackedNode2Cov⟩
  · exact ⟨s8_187PackedNode3Bound,s8_187PackedNode3Links,s8_187PackedNode3Cov⟩
  · exact ⟨s8_187PackedNode4Bound,s8_187PackedNode4Links,s8_187PackedNode4Cov⟩
  · exact ⟨s8_187PackedNode5Bound,s8_187PackedNode5Links,s8_187PackedNode5Cov⟩
  · exact ⟨s8_187PackedNode6Bound,s8_187PackedNode6Links,s8_187PackedNode6Cov⟩
  · exact ⟨s8_187PackedNode7Bound,s8_187PackedNode7Links,s8_187PackedNode7Cov⟩
  · exact ⟨s8_187PackedNode8Bound,s8_187PackedNode8Links,s8_187PackedNode8Cov⟩
  · exact ⟨s8_187PackedNode9Bound,s8_187PackedNode9Links,s8_187PackedNode9Cov⟩
  · exact ⟨s8_187PackedNode10Bound,s8_187PackedNode10Links,s8_187PackedNode10Cov⟩
  · exact ⟨s8_187PackedNode11Bound,s8_187PackedNode11Links,s8_187PackedNode11Cov⟩
  · exact ⟨s8_187PackedNode12Bound,s8_187PackedNode12Links,s8_187PackedNode12Cov⟩
  · exact ⟨s8_187PackedNode13Bound,s8_187PackedNode13Links,s8_187PackedNode13Cov⟩
  · exact ⟨s8_187PackedNode14Bound,s8_187PackedNode14Links,s8_187PackedNode14Cov⟩
  · exact ⟨s8_187PackedNode15Bound,s8_187PackedNode15Links,s8_187PackedNode15Cov⟩
  · exact ⟨s8_187PackedNode16Bound,s8_187PackedNode16Links,s8_187PackedNode16Cov⟩
  · exact ⟨s8_187PackedNode17Bound,s8_187PackedNode17Links,s8_187PackedNode17Cov⟩
  · exact ⟨s8_187PackedNode18Bound,s8_187PackedNode18Links,s8_187PackedNode18Cov⟩
  · exact ⟨s8_187PackedNode19Bound,s8_187PackedNode19Links,s8_187PackedNode19Cov⟩
  · exact ⟨s8_187PackedNode20Bound,s8_187PackedNode20Links,s8_187PackedNode20Cov⟩
  · exact ⟨s8_187PackedNode21Bound,s8_187PackedNode21Links,s8_187PackedNode21Cov⟩
  · exact ⟨s8_187PackedNode22Bound,s8_187PackedNode22Links,s8_187PackedNode22Cov⟩
  · exact ⟨s8_187PackedNode23Bound,s8_187PackedNode23Links,s8_187PackedNode23Cov⟩
  · exact ⟨s8_187PackedNode24Bound,s8_187PackedNode24Links,s8_187PackedNode24Cov⟩
  · exact ⟨s8_187PackedNode25Bound,s8_187PackedNode25Links,s8_187PackedNode25Cov⟩
  · exact ⟨s8_187PackedNode26Bound,s8_187PackedNode26Links,s8_187PackedNode26Cov⟩
  · exact ⟨s8_187PackedNode27Bound,s8_187PackedNode27Links,s8_187PackedNode27Cov⟩
  · exact ⟨s8_187PackedNode28Bound,s8_187PackedNode28Links,s8_187PackedNode28Cov⟩
  · exact ⟨s8_187PackedNode29Bound,s8_187PackedNode29Links,s8_187PackedNode29Cov⟩
  · exact ⟨s8_187PackedNode30Bound,s8_187PackedNode30Links,s8_187PackedNode30Cov⟩
  · exact ⟨s8_187PackedNode31Bound,s8_187PackedNode31Links,s8_187PackedNode31Cov⟩
  · exact ⟨s8_187PackedNode32Bound,s8_187PackedNode32Links,s8_187PackedNode32Cov⟩
  · exact ⟨s8_187PackedNode33Bound,s8_187PackedNode33Links,s8_187PackedNode33Cov⟩
  · exact ⟨s8_187PackedNode34Bound,s8_187PackedNode34Links,s8_187PackedNode34Cov⟩
  · exact ⟨s8_187PackedNode35Bound,s8_187PackedNode35Links,s8_187PackedNode35Cov⟩
  · exact ⟨s8_187PackedNode36Bound,s8_187PackedNode36Links,s8_187PackedNode36Cov⟩
  · exact ⟨s8_187PackedNode37Bound,s8_187PackedNode37Links,s8_187PackedNode37Cov⟩
  · exact ⟨s8_187PackedNode38Bound,s8_187PackedNode38Links,s8_187PackedNode38Cov⟩
  · exact ⟨s8_187PackedNode39Bound,s8_187PackedNode39Links,s8_187PackedNode39Cov⟩
  · exact ⟨s8_187PackedNode40Bound,s8_187PackedNode40Links,s8_187PackedNode40Cov⟩
  · exact ⟨s8_187PackedNode41Bound,s8_187PackedNode41Links,s8_187PackedNode41Cov⟩
  · exact ⟨s8_187PackedNode42Bound,s8_187PackedNode42Links,s8_187PackedNode42Cov⟩
theorem s8_187NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 187)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_187Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_187Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_187Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_187RootOK i hi)
  exact r78_exceptDag s8_187Tab s8_187Nodes s8_187Cuts s8_187LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
