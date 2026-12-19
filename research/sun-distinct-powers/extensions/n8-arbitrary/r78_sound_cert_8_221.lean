import r78_sound_packcert_8_221_node0
import r78_sound_packcert_8_221_node4
import r78_sound_packcert_8_221_node8
import r78_sound_packcert_8_221_node12
import r78_sound_packcert_8_221_node16
import r78_sound_packcert_8_221_node20
import r78_sound_packcert_8_221_node24
import r78_sound_packcert_8_221_node28
import r78_sound_packcert_8_221_node32
import r78_sound_packcert_8_221_node36
import r78_sound_packcert_8_221_node40
import r78_sound_packcert_8_221_node44
import r78_sound_packcert_8_221_node48
import r78_sound_packcert_8_221_node52
import r78_sound_sparsecert_8_221_checkMeta
import r78_sound_sparsecert_8_221_checkRange0
import r78_sound_sparsecert_8_221_checkShape
import r78_sound_sparsecert_8_221_checkTriangles0
import r78_sound_sparsecert_8_221_checkTriangles2
import r78_sound_sparsecert_8_221_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_221LocalAll (i : Nat) (hi : i < s8_221Nodes.size) :
    r78_exceptBoundOK s8_221Tab s8_221Nodes[i]! s8_221Cuts[i]! = true ∧
    r78_scalarLinks s8_221Nodes i = true ∧
    (∀ y < s8_221Tab.d, y ∉ s8_221Nodes[i]!.vs.toFinset →
      s8_221Cuts[i]! < r78_cross s8_221Tab s8_221Nodes[i]!.vs.toFinset y →
      y ∈ s8_221Nodes[i]!.ys ∨ y ∈ s8_221Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_221Nodes.size = 56 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_221PackedNode0Bound,s8_221PackedNode0Links,s8_221PackedNode0Cov⟩
  · exact ⟨s8_221PackedNode1Bound,s8_221PackedNode1Links,s8_221PackedNode1Cov⟩
  · exact ⟨s8_221PackedNode2Bound,s8_221PackedNode2Links,s8_221PackedNode2Cov⟩
  · exact ⟨s8_221PackedNode3Bound,s8_221PackedNode3Links,s8_221PackedNode3Cov⟩
  · exact ⟨s8_221PackedNode4Bound,s8_221PackedNode4Links,s8_221PackedNode4Cov⟩
  · exact ⟨s8_221PackedNode5Bound,s8_221PackedNode5Links,s8_221PackedNode5Cov⟩
  · exact ⟨s8_221PackedNode6Bound,s8_221PackedNode6Links,s8_221PackedNode6Cov⟩
  · exact ⟨s8_221PackedNode7Bound,s8_221PackedNode7Links,s8_221PackedNode7Cov⟩
  · exact ⟨s8_221PackedNode8Bound,s8_221PackedNode8Links,s8_221PackedNode8Cov⟩
  · exact ⟨s8_221PackedNode9Bound,s8_221PackedNode9Links,s8_221PackedNode9Cov⟩
  · exact ⟨s8_221PackedNode10Bound,s8_221PackedNode10Links,s8_221PackedNode10Cov⟩
  · exact ⟨s8_221PackedNode11Bound,s8_221PackedNode11Links,s8_221PackedNode11Cov⟩
  · exact ⟨s8_221PackedNode12Bound,s8_221PackedNode12Links,s8_221PackedNode12Cov⟩
  · exact ⟨s8_221PackedNode13Bound,s8_221PackedNode13Links,s8_221PackedNode13Cov⟩
  · exact ⟨s8_221PackedNode14Bound,s8_221PackedNode14Links,s8_221PackedNode14Cov⟩
  · exact ⟨s8_221PackedNode15Bound,s8_221PackedNode15Links,s8_221PackedNode15Cov⟩
  · exact ⟨s8_221PackedNode16Bound,s8_221PackedNode16Links,s8_221PackedNode16Cov⟩
  · exact ⟨s8_221PackedNode17Bound,s8_221PackedNode17Links,s8_221PackedNode17Cov⟩
  · exact ⟨s8_221PackedNode18Bound,s8_221PackedNode18Links,s8_221PackedNode18Cov⟩
  · exact ⟨s8_221PackedNode19Bound,s8_221PackedNode19Links,s8_221PackedNode19Cov⟩
  · exact ⟨s8_221PackedNode20Bound,s8_221PackedNode20Links,s8_221PackedNode20Cov⟩
  · exact ⟨s8_221PackedNode21Bound,s8_221PackedNode21Links,s8_221PackedNode21Cov⟩
  · exact ⟨s8_221PackedNode22Bound,s8_221PackedNode22Links,s8_221PackedNode22Cov⟩
  · exact ⟨s8_221PackedNode23Bound,s8_221PackedNode23Links,s8_221PackedNode23Cov⟩
  · exact ⟨s8_221PackedNode24Bound,s8_221PackedNode24Links,s8_221PackedNode24Cov⟩
  · exact ⟨s8_221PackedNode25Bound,s8_221PackedNode25Links,s8_221PackedNode25Cov⟩
  · exact ⟨s8_221PackedNode26Bound,s8_221PackedNode26Links,s8_221PackedNode26Cov⟩
  · exact ⟨s8_221PackedNode27Bound,s8_221PackedNode27Links,s8_221PackedNode27Cov⟩
  · exact ⟨s8_221PackedNode28Bound,s8_221PackedNode28Links,s8_221PackedNode28Cov⟩
  · exact ⟨s8_221PackedNode29Bound,s8_221PackedNode29Links,s8_221PackedNode29Cov⟩
  · exact ⟨s8_221PackedNode30Bound,s8_221PackedNode30Links,s8_221PackedNode30Cov⟩
  · exact ⟨s8_221PackedNode31Bound,s8_221PackedNode31Links,s8_221PackedNode31Cov⟩
  · exact ⟨s8_221PackedNode32Bound,s8_221PackedNode32Links,s8_221PackedNode32Cov⟩
  · exact ⟨s8_221PackedNode33Bound,s8_221PackedNode33Links,s8_221PackedNode33Cov⟩
  · exact ⟨s8_221PackedNode34Bound,s8_221PackedNode34Links,s8_221PackedNode34Cov⟩
  · exact ⟨s8_221PackedNode35Bound,s8_221PackedNode35Links,s8_221PackedNode35Cov⟩
  · exact ⟨s8_221PackedNode36Bound,s8_221PackedNode36Links,s8_221PackedNode36Cov⟩
  · exact ⟨s8_221PackedNode37Bound,s8_221PackedNode37Links,s8_221PackedNode37Cov⟩
  · exact ⟨s8_221PackedNode38Bound,s8_221PackedNode38Links,s8_221PackedNode38Cov⟩
  · exact ⟨s8_221PackedNode39Bound,s8_221PackedNode39Links,s8_221PackedNode39Cov⟩
  · exact ⟨s8_221PackedNode40Bound,s8_221PackedNode40Links,s8_221PackedNode40Cov⟩
  · exact ⟨s8_221PackedNode41Bound,s8_221PackedNode41Links,s8_221PackedNode41Cov⟩
  · exact ⟨s8_221PackedNode42Bound,s8_221PackedNode42Links,s8_221PackedNode42Cov⟩
  · exact ⟨s8_221PackedNode43Bound,s8_221PackedNode43Links,s8_221PackedNode43Cov⟩
  · exact ⟨s8_221PackedNode44Bound,s8_221PackedNode44Links,s8_221PackedNode44Cov⟩
  · exact ⟨s8_221PackedNode45Bound,s8_221PackedNode45Links,s8_221PackedNode45Cov⟩
  · exact ⟨s8_221PackedNode46Bound,s8_221PackedNode46Links,s8_221PackedNode46Cov⟩
  · exact ⟨s8_221PackedNode47Bound,s8_221PackedNode47Links,s8_221PackedNode47Cov⟩
  · exact ⟨s8_221PackedNode48Bound,s8_221PackedNode48Links,s8_221PackedNode48Cov⟩
  · exact ⟨s8_221PackedNode49Bound,s8_221PackedNode49Links,s8_221PackedNode49Cov⟩
  · exact ⟨s8_221PackedNode50Bound,s8_221PackedNode50Links,s8_221PackedNode50Cov⟩
  · exact ⟨s8_221PackedNode51Bound,s8_221PackedNode51Links,s8_221PackedNode51Cov⟩
  · exact ⟨s8_221PackedNode52Bound,s8_221PackedNode52Links,s8_221PackedNode52Cov⟩
  · exact ⟨s8_221PackedNode53Bound,s8_221PackedNode53Links,s8_221PackedNode53Cov⟩
  · exact ⟨s8_221PackedNode54Bound,s8_221PackedNode54Links,s8_221PackedNode54Cov⟩
  · exact ⟨s8_221PackedNode55Bound,s8_221PackedNode55Links,s8_221PackedNode55Cov⟩
theorem s8_221NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 221)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_221Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_221Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_221Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_221RootOK i hi)
  exact r78_exceptDag s8_221Tab s8_221Nodes s8_221Cuts s8_221LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
