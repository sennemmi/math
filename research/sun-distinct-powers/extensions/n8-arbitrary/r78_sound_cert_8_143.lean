import r78_sound_packcert_8_143_node0
import r78_sound_packcert_8_143_node4
import r78_sound_packcert_8_143_node8
import r78_sound_packcert_8_143_node12
import r78_sound_packcert_8_143_node16
import r78_sound_packcert_8_143_node20
import r78_sound_packcert_8_143_node24
import r78_sound_packcert_8_143_node28
import r78_sound_packcert_8_143_node32
import r78_sound_packcert_8_143_node36
import r78_sound_packcert_8_143_node40
import r78_sound_packcert_8_143_node44
import r78_sound_packcert_8_143_node48
import r78_sound_packcert_8_143_node52
import r78_sound_packcert_8_143_node56
import r78_sound_packcert_8_143_node60
import r78_sound_packcert_8_143_node64
import r78_sound_packcert_8_143_node68
import r78_sound_packcert_8_143_node72
import r78_sound_packcert_8_143_node76
import r78_sound_packcert_8_143_node80
import r78_sound_packcert_8_143_node84
import r78_sound_sparsecert_8_143_checkMeta
import r78_sound_sparsecert_8_143_checkRange0
import r78_sound_sparsecert_8_143_checkShape
import r78_sound_sparsecert_8_143_checkTriangles0
import r78_sound_sparsecert_8_143_checkTriangles2
import r78_sound_sparsecert_8_143_checkTriangles4
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s8_143LocalAll (i : Nat) (hi : i < s8_143Nodes.size) :
    r78_exceptBoundOK s8_143Tab s8_143Nodes[i]! s8_143Cuts[i]! = true ∧
    r78_scalarLinks s8_143Nodes i = true ∧
    (∀ y < s8_143Tab.d, y ∉ s8_143Nodes[i]!.vs.toFinset →
      s8_143Cuts[i]! < r78_cross s8_143Tab s8_143Nodes[i]!.vs.toFinset y →
      y ∈ s8_143Nodes[i]!.ys ∨ y ∈ s8_143Nodes[i]!.children.map Prod.fst) := by
  have hs : s8_143Nodes.size = 85 := rfl
  rw [hs] at hi
  interval_cases i
  · exact ⟨s8_143PackedNode0Bound,s8_143PackedNode0Links,s8_143PackedNode0Cov⟩
  · exact ⟨s8_143PackedNode1Bound,s8_143PackedNode1Links,s8_143PackedNode1Cov⟩
  · exact ⟨s8_143PackedNode2Bound,s8_143PackedNode2Links,s8_143PackedNode2Cov⟩
  · exact ⟨s8_143PackedNode3Bound,s8_143PackedNode3Links,s8_143PackedNode3Cov⟩
  · exact ⟨s8_143PackedNode4Bound,s8_143PackedNode4Links,s8_143PackedNode4Cov⟩
  · exact ⟨s8_143PackedNode5Bound,s8_143PackedNode5Links,s8_143PackedNode5Cov⟩
  · exact ⟨s8_143PackedNode6Bound,s8_143PackedNode6Links,s8_143PackedNode6Cov⟩
  · exact ⟨s8_143PackedNode7Bound,s8_143PackedNode7Links,s8_143PackedNode7Cov⟩
  · exact ⟨s8_143PackedNode8Bound,s8_143PackedNode8Links,s8_143PackedNode8Cov⟩
  · exact ⟨s8_143PackedNode9Bound,s8_143PackedNode9Links,s8_143PackedNode9Cov⟩
  · exact ⟨s8_143PackedNode10Bound,s8_143PackedNode10Links,s8_143PackedNode10Cov⟩
  · exact ⟨s8_143PackedNode11Bound,s8_143PackedNode11Links,s8_143PackedNode11Cov⟩
  · exact ⟨s8_143PackedNode12Bound,s8_143PackedNode12Links,s8_143PackedNode12Cov⟩
  · exact ⟨s8_143PackedNode13Bound,s8_143PackedNode13Links,s8_143PackedNode13Cov⟩
  · exact ⟨s8_143PackedNode14Bound,s8_143PackedNode14Links,s8_143PackedNode14Cov⟩
  · exact ⟨s8_143PackedNode15Bound,s8_143PackedNode15Links,s8_143PackedNode15Cov⟩
  · exact ⟨s8_143PackedNode16Bound,s8_143PackedNode16Links,s8_143PackedNode16Cov⟩
  · exact ⟨s8_143PackedNode17Bound,s8_143PackedNode17Links,s8_143PackedNode17Cov⟩
  · exact ⟨s8_143PackedNode18Bound,s8_143PackedNode18Links,s8_143PackedNode18Cov⟩
  · exact ⟨s8_143PackedNode19Bound,s8_143PackedNode19Links,s8_143PackedNode19Cov⟩
  · exact ⟨s8_143PackedNode20Bound,s8_143PackedNode20Links,s8_143PackedNode20Cov⟩
  · exact ⟨s8_143PackedNode21Bound,s8_143PackedNode21Links,s8_143PackedNode21Cov⟩
  · exact ⟨s8_143PackedNode22Bound,s8_143PackedNode22Links,s8_143PackedNode22Cov⟩
  · exact ⟨s8_143PackedNode23Bound,s8_143PackedNode23Links,s8_143PackedNode23Cov⟩
  · exact ⟨s8_143PackedNode24Bound,s8_143PackedNode24Links,s8_143PackedNode24Cov⟩
  · exact ⟨s8_143PackedNode25Bound,s8_143PackedNode25Links,s8_143PackedNode25Cov⟩
  · exact ⟨s8_143PackedNode26Bound,s8_143PackedNode26Links,s8_143PackedNode26Cov⟩
  · exact ⟨s8_143PackedNode27Bound,s8_143PackedNode27Links,s8_143PackedNode27Cov⟩
  · exact ⟨s8_143PackedNode28Bound,s8_143PackedNode28Links,s8_143PackedNode28Cov⟩
  · exact ⟨s8_143PackedNode29Bound,s8_143PackedNode29Links,s8_143PackedNode29Cov⟩
  · exact ⟨s8_143PackedNode30Bound,s8_143PackedNode30Links,s8_143PackedNode30Cov⟩
  · exact ⟨s8_143PackedNode31Bound,s8_143PackedNode31Links,s8_143PackedNode31Cov⟩
  · exact ⟨s8_143PackedNode32Bound,s8_143PackedNode32Links,s8_143PackedNode32Cov⟩
  · exact ⟨s8_143PackedNode33Bound,s8_143PackedNode33Links,s8_143PackedNode33Cov⟩
  · exact ⟨s8_143PackedNode34Bound,s8_143PackedNode34Links,s8_143PackedNode34Cov⟩
  · exact ⟨s8_143PackedNode35Bound,s8_143PackedNode35Links,s8_143PackedNode35Cov⟩
  · exact ⟨s8_143PackedNode36Bound,s8_143PackedNode36Links,s8_143PackedNode36Cov⟩
  · exact ⟨s8_143PackedNode37Bound,s8_143PackedNode37Links,s8_143PackedNode37Cov⟩
  · exact ⟨s8_143PackedNode38Bound,s8_143PackedNode38Links,s8_143PackedNode38Cov⟩
  · exact ⟨s8_143PackedNode39Bound,s8_143PackedNode39Links,s8_143PackedNode39Cov⟩
  · exact ⟨s8_143PackedNode40Bound,s8_143PackedNode40Links,s8_143PackedNode40Cov⟩
  · exact ⟨s8_143PackedNode41Bound,s8_143PackedNode41Links,s8_143PackedNode41Cov⟩
  · exact ⟨s8_143PackedNode42Bound,s8_143PackedNode42Links,s8_143PackedNode42Cov⟩
  · exact ⟨s8_143PackedNode43Bound,s8_143PackedNode43Links,s8_143PackedNode43Cov⟩
  · exact ⟨s8_143PackedNode44Bound,s8_143PackedNode44Links,s8_143PackedNode44Cov⟩
  · exact ⟨s8_143PackedNode45Bound,s8_143PackedNode45Links,s8_143PackedNode45Cov⟩
  · exact ⟨s8_143PackedNode46Bound,s8_143PackedNode46Links,s8_143PackedNode46Cov⟩
  · exact ⟨s8_143PackedNode47Bound,s8_143PackedNode47Links,s8_143PackedNode47Cov⟩
  · exact ⟨s8_143PackedNode48Bound,s8_143PackedNode48Links,s8_143PackedNode48Cov⟩
  · exact ⟨s8_143PackedNode49Bound,s8_143PackedNode49Links,s8_143PackedNode49Cov⟩
  · exact ⟨s8_143PackedNode50Bound,s8_143PackedNode50Links,s8_143PackedNode50Cov⟩
  · exact ⟨s8_143PackedNode51Bound,s8_143PackedNode51Links,s8_143PackedNode51Cov⟩
  · exact ⟨s8_143PackedNode52Bound,s8_143PackedNode52Links,s8_143PackedNode52Cov⟩
  · exact ⟨s8_143PackedNode53Bound,s8_143PackedNode53Links,s8_143PackedNode53Cov⟩
  · exact ⟨s8_143PackedNode54Bound,s8_143PackedNode54Links,s8_143PackedNode54Cov⟩
  · exact ⟨s8_143PackedNode55Bound,s8_143PackedNode55Links,s8_143PackedNode55Cov⟩
  · exact ⟨s8_143PackedNode56Bound,s8_143PackedNode56Links,s8_143PackedNode56Cov⟩
  · exact ⟨s8_143PackedNode57Bound,s8_143PackedNode57Links,s8_143PackedNode57Cov⟩
  · exact ⟨s8_143PackedNode58Bound,s8_143PackedNode58Links,s8_143PackedNode58Cov⟩
  · exact ⟨s8_143PackedNode59Bound,s8_143PackedNode59Links,s8_143PackedNode59Cov⟩
  · exact ⟨s8_143PackedNode60Bound,s8_143PackedNode60Links,s8_143PackedNode60Cov⟩
  · exact ⟨s8_143PackedNode61Bound,s8_143PackedNode61Links,s8_143PackedNode61Cov⟩
  · exact ⟨s8_143PackedNode62Bound,s8_143PackedNode62Links,s8_143PackedNode62Cov⟩
  · exact ⟨s8_143PackedNode63Bound,s8_143PackedNode63Links,s8_143PackedNode63Cov⟩
  · exact ⟨s8_143PackedNode64Bound,s8_143PackedNode64Links,s8_143PackedNode64Cov⟩
  · exact ⟨s8_143PackedNode65Bound,s8_143PackedNode65Links,s8_143PackedNode65Cov⟩
  · exact ⟨s8_143PackedNode66Bound,s8_143PackedNode66Links,s8_143PackedNode66Cov⟩
  · exact ⟨s8_143PackedNode67Bound,s8_143PackedNode67Links,s8_143PackedNode67Cov⟩
  · exact ⟨s8_143PackedNode68Bound,s8_143PackedNode68Links,s8_143PackedNode68Cov⟩
  · exact ⟨s8_143PackedNode69Bound,s8_143PackedNode69Links,s8_143PackedNode69Cov⟩
  · exact ⟨s8_143PackedNode70Bound,s8_143PackedNode70Links,s8_143PackedNode70Cov⟩
  · exact ⟨s8_143PackedNode71Bound,s8_143PackedNode71Links,s8_143PackedNode71Cov⟩
  · exact ⟨s8_143PackedNode72Bound,s8_143PackedNode72Links,s8_143PackedNode72Cov⟩
  · exact ⟨s8_143PackedNode73Bound,s8_143PackedNode73Links,s8_143PackedNode73Cov⟩
  · exact ⟨s8_143PackedNode74Bound,s8_143PackedNode74Links,s8_143PackedNode74Cov⟩
  · exact ⟨s8_143PackedNode75Bound,s8_143PackedNode75Links,s8_143PackedNode75Cov⟩
  · exact ⟨s8_143PackedNode76Bound,s8_143PackedNode76Links,s8_143PackedNode76Cov⟩
  · exact ⟨s8_143PackedNode77Bound,s8_143PackedNode77Links,s8_143PackedNode77Cov⟩
  · exact ⟨s8_143PackedNode78Bound,s8_143PackedNode78Links,s8_143PackedNode78Cov⟩
  · exact ⟨s8_143PackedNode79Bound,s8_143PackedNode79Links,s8_143PackedNode79Cov⟩
  · exact ⟨s8_143PackedNode80Bound,s8_143PackedNode80Links,s8_143PackedNode80Cov⟩
  · exact ⟨s8_143PackedNode81Bound,s8_143PackedNode81Links,s8_143PackedNode81Cov⟩
  · exact ⟨s8_143PackedNode82Bound,s8_143PackedNode82Links,s8_143PackedNode82Cov⟩
  · exact ⟨s8_143PackedNode83Bound,s8_143PackedNode83Links,s8_143PackedNode83Cov⟩
  · exact ⟨s8_143PackedNode84Bound,s8_143PackedNode84Links,s8_143PackedNode84Cov⟩
theorem s8_143NoCompletion (B : Finset Nat) (hB : B.card=8)
    (hrange : ∀ j∈B,j < 143)
    (hlarge : 2*(8*(8-1)) ≤ directedScore (r78_valPair s8_143Tab) B +
      2*r78_correction 8)
    (a : List Nat) (ha : a∈s8_143Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s8_143Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s8_143RootOK i hi)
  exact r78_exceptDag s8_143Tab s8_143Nodes s8_143Cuts s8_143LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
