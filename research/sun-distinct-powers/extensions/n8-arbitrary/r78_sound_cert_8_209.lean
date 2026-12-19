import r78_sound_packcert_8_209_node0
import r78_sound_packcert_8_209_node4
import r78_sound_packcert_8_209_node8
import r78_sound_packcert_8_209_node12
import r78_sound_packcert_8_209_node16
import r78_sound_packcert_8_209_node20
import r78_sound_packcert_8_209_node24
import r78_sound_packcert_8_209_node28
import r78_sound_packcert_8_209_node32
import r78_sound_packcert_8_209_node36
import r78_sound_packcert_8_209_node40
import r78_sound_packcert_8_209_node44
import r78_sound_sparsecert_8_209_checkMeta
import r78_sound_sparsecert_8_209_checkRange0
import r78_sound_sparsecert_8_209_checkShape
import r78_sound_sparsecert_8_209_checkTriangles0
import r78_sound_sparsecert_8_209_checkTriangles2
import r78_sound_sparsecert_8_209_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_209LocalAll (i : Nat) (hi : i < s8_209Nodes.size) :
    r78_exceptBoundOK s8_209Tab s8_209Nodes[i]! s8_209Cuts[i]! = true ∧
    r78_scalarLinks s8_209Nodes i = true ∧
    (∀ y < s8_209Tab.d, y ∉ s8_209Nodes[i]!.vs.toFinset →
      s8_209Cuts[i]! < r78_cross s8_209Tab s8_209Nodes[i]!.vs.toFinset y →
      y ∈ s8_209Nodes[i]!.ys ∨ y ∈ s8_209Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_209Nodes.size = 48 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_209PackedNode0Bound,s8_209PackedNode0Links,s8_209PackedNode0Cov⟩
  · exact ⟨s8_209PackedNode1Bound,s8_209PackedNode1Links,s8_209PackedNode1Cov⟩
  · exact ⟨s8_209PackedNode2Bound,s8_209PackedNode2Links,s8_209PackedNode2Cov⟩
  · exact ⟨s8_209PackedNode3Bound,s8_209PackedNode3Links,s8_209PackedNode3Cov⟩
  · exact ⟨s8_209PackedNode4Bound,s8_209PackedNode4Links,s8_209PackedNode4Cov⟩
  · exact ⟨s8_209PackedNode5Bound,s8_209PackedNode5Links,s8_209PackedNode5Cov⟩
  · exact ⟨s8_209PackedNode6Bound,s8_209PackedNode6Links,s8_209PackedNode6Cov⟩
  · exact ⟨s8_209PackedNode7Bound,s8_209PackedNode7Links,s8_209PackedNode7Cov⟩
  · exact ⟨s8_209PackedNode8Bound,s8_209PackedNode8Links,s8_209PackedNode8Cov⟩
  · exact ⟨s8_209PackedNode9Bound,s8_209PackedNode9Links,s8_209PackedNode9Cov⟩
  · exact ⟨s8_209PackedNode10Bound,s8_209PackedNode10Links,s8_209PackedNode10Cov⟩
  · exact ⟨s8_209PackedNode11Bound,s8_209PackedNode11Links,s8_209PackedNode11Cov⟩
  · exact ⟨s8_209PackedNode12Bound,s8_209PackedNode12Links,s8_209PackedNode12Cov⟩
  · exact ⟨s8_209PackedNode13Bound,s8_209PackedNode13Links,s8_209PackedNode13Cov⟩
  · exact ⟨s8_209PackedNode14Bound,s8_209PackedNode14Links,s8_209PackedNode14Cov⟩
  · exact ⟨s8_209PackedNode15Bound,s8_209PackedNode15Links,s8_209PackedNode15Cov⟩
  · exact ⟨s8_209PackedNode16Bound,s8_209PackedNode16Links,s8_209PackedNode16Cov⟩
  · exact ⟨s8_209PackedNode17Bound,s8_209PackedNode17Links,s8_209PackedNode17Cov⟩
  · exact ⟨s8_209PackedNode18Bound,s8_209PackedNode18Links,s8_209PackedNode18Cov⟩
  · exact ⟨s8_209PackedNode19Bound,s8_209PackedNode19Links,s8_209PackedNode19Cov⟩
  · exact ⟨s8_209PackedNode20Bound,s8_209PackedNode20Links,s8_209PackedNode20Cov⟩
  · exact ⟨s8_209PackedNode21Bound,s8_209PackedNode21Links,s8_209PackedNode21Cov⟩
  · exact ⟨s8_209PackedNode22Bound,s8_209PackedNode22Links,s8_209PackedNode22Cov⟩
  · exact ⟨s8_209PackedNode23Bound,s8_209PackedNode23Links,s8_209PackedNode23Cov⟩
  · exact ⟨s8_209PackedNode24Bound,s8_209PackedNode24Links,s8_209PackedNode24Cov⟩
  · exact ⟨s8_209PackedNode25Bound,s8_209PackedNode25Links,s8_209PackedNode25Cov⟩
  · exact ⟨s8_209PackedNode26Bound,s8_209PackedNode26Links,s8_209PackedNode26Cov⟩
  · exact ⟨s8_209PackedNode27Bound,s8_209PackedNode27Links,s8_209PackedNode27Cov⟩
  · exact ⟨s8_209PackedNode28Bound,s8_209PackedNode28Links,s8_209PackedNode28Cov⟩
  · exact ⟨s8_209PackedNode29Bound,s8_209PackedNode29Links,s8_209PackedNode29Cov⟩
  · exact ⟨s8_209PackedNode30Bound,s8_209PackedNode30Links,s8_209PackedNode30Cov⟩
  · exact ⟨s8_209PackedNode31Bound,s8_209PackedNode31Links,s8_209PackedNode31Cov⟩
  · exact ⟨s8_209PackedNode32Bound,s8_209PackedNode32Links,s8_209PackedNode32Cov⟩
  · exact ⟨s8_209PackedNode33Bound,s8_209PackedNode33Links,s8_209PackedNode33Cov⟩
  · exact ⟨s8_209PackedNode34Bound,s8_209PackedNode34Links,s8_209PackedNode34Cov⟩
  · exact ⟨s8_209PackedNode35Bound,s8_209PackedNode35Links,s8_209PackedNode35Cov⟩
  · exact ⟨s8_209PackedNode36Bound,s8_209PackedNode36Links,s8_209PackedNode36Cov⟩
  · exact ⟨s8_209PackedNode37Bound,s8_209PackedNode37Links,s8_209PackedNode37Cov⟩
  · exact ⟨s8_209PackedNode38Bound,s8_209PackedNode38Links,s8_209PackedNode38Cov⟩
  · exact ⟨s8_209PackedNode39Bound,s8_209PackedNode39Links,s8_209PackedNode39Cov⟩
  · exact ⟨s8_209PackedNode40Bound,s8_209PackedNode40Links,s8_209PackedNode40Cov⟩
  · exact ⟨s8_209PackedNode41Bound,s8_209PackedNode41Links,s8_209PackedNode41Cov⟩
  · exact ⟨s8_209PackedNode42Bound,s8_209PackedNode42Links,s8_209PackedNode42Cov⟩
  · exact ⟨s8_209PackedNode43Bound,s8_209PackedNode43Links,s8_209PackedNode43Cov⟩
  · exact ⟨s8_209PackedNode44Bound,s8_209PackedNode44Links,s8_209PackedNode44Cov⟩
  · exact ⟨s8_209PackedNode45Bound,s8_209PackedNode45Links,s8_209PackedNode45Cov⟩
  · exact ⟨s8_209PackedNode46Bound,s8_209PackedNode46Links,s8_209PackedNode46Cov⟩
  · exact ⟨s8_209PackedNode47Bound,s8_209PackedNode47Links,s8_209PackedNode47Cov⟩
theorem s8_209NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 209)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_209Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_209Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_209Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_209RootOK i hi)
  exact r78_exceptDag s8_209Tab s8_209Nodes s8_209Cuts s8_209LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
