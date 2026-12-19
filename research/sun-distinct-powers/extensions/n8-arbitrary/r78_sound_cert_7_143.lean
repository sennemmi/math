import r78_sound_cert_7_143_baglist
import r78_sound_cert_7_143_bag
import r78_sound_cert_7_143_iv
import r78_sound_cert_7_143_range0
import r78_sound_cert_7_143_range80
import r78_sound_cert_7_143_poslit
import r78_sound_cert_7_143_seedslit
import r78_sound_cert_7_143_tri0
import r78_sound_cert_7_143_tri4
import r78_sound_cert_7_143_tri8
import r78_sound_cert_7_143_tri12
import r78_sound_cert_7_143_tri16
import r78_sound_cert_7_143_tri20
import r78_sound_cert_7_143_tri24
import r78_sound_cert_7_143_tri28
import r78_sound_cert_7_143_tri32
import r78_sound_cert_7_143_poslength
import r78_sound_cert_7_143_rootok
import r78_sound_cert_7_143_local0
import r78_sound_cert_7_143_local1
import r78_sound_cert_7_143_local2
import r78_sound_cert_7_143_local3
import r78_sound_cert_7_143_local4
import r78_sound_cert_7_143_local5
import r78_sound_cert_7_143_local6
import r78_sound_cert_7_143_local7
import r78_sound_cert_7_143_local8
import r78_sound_cert_7_143_local9
import r78_sound_cert_7_143_local10
import r78_sound_cert_7_143_local11
import r78_sound_cert_7_143_local12
import r78_sound_cert_7_143_local13
import r78_sound_cert_7_143_local14
import r78_sound_cert_7_143_local15
import r78_sound_cert_7_143_local16
import r78_sound_cert_7_143_local17
import r78_sound_cert_7_143_local18
import r78_sound_cert_7_143_local19
import r78_sound_cert_7_143_local20
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
theorem s7_143LocalAll (i : Nat) (hi : i < s7_143Nodes.size) :
    r78_coverSetOK s7_143Tab s7_143Nodes[i]! s7_143Cuts[i]! = true ∧
    r78_scalarLinks s7_143Nodes i = true := by
  have hsize : s7_143Nodes.size = 21 := rfl
  rw [hsize] at hi
  by_cases h0 : i < 1
  · exact (r78_coverBlock_spec _ _ _ 0 1 i ⟨by omega,by omega⟩ s7_143Local0).2
  by_cases h1 : i < 2
  · exact (r78_coverBlock_spec _ _ _ 1 1 i ⟨by omega,by omega⟩ s7_143Local1).2
  by_cases h2 : i < 3
  · exact (r78_coverBlock_spec _ _ _ 2 1 i ⟨by omega,by omega⟩ s7_143Local2).2
  by_cases h3 : i < 4
  · exact (r78_coverBlock_spec _ _ _ 3 1 i ⟨by omega,by omega⟩ s7_143Local3).2
  by_cases h4 : i < 5
  · exact (r78_coverBlock_spec _ _ _ 4 1 i ⟨by omega,by omega⟩ s7_143Local4).2
  by_cases h5 : i < 6
  · exact (r78_coverBlock_spec _ _ _ 5 1 i ⟨by omega,by omega⟩ s7_143Local5).2
  by_cases h6 : i < 7
  · exact (r78_coverBlock_spec _ _ _ 6 1 i ⟨by omega,by omega⟩ s7_143Local6).2
  by_cases h7 : i < 8
  · exact (r78_coverBlock_spec _ _ _ 7 1 i ⟨by omega,by omega⟩ s7_143Local7).2
  by_cases h8 : i < 9
  · exact (r78_coverBlock_spec _ _ _ 8 1 i ⟨by omega,by omega⟩ s7_143Local8).2
  by_cases h9 : i < 10
  · exact (r78_coverBlock_spec _ _ _ 9 1 i ⟨by omega,by omega⟩ s7_143Local9).2
  by_cases h10 : i < 11
  · exact (r78_coverBlock_spec _ _ _ 10 1 i ⟨by omega,by omega⟩ s7_143Local10).2
  by_cases h11 : i < 12
  · exact (r78_coverBlock_spec _ _ _ 11 1 i ⟨by omega,by omega⟩ s7_143Local11).2
  by_cases h12 : i < 13
  · exact (r78_coverBlock_spec _ _ _ 12 1 i ⟨by omega,by omega⟩ s7_143Local12).2
  by_cases h13 : i < 14
  · exact (r78_coverBlock_spec _ _ _ 13 1 i ⟨by omega,by omega⟩ s7_143Local13).2
  by_cases h14 : i < 15
  · exact (r78_coverBlock_spec _ _ _ 14 1 i ⟨by omega,by omega⟩ s7_143Local14).2
  by_cases h15 : i < 16
  · exact (r78_coverBlock_spec _ _ _ 15 1 i ⟨by omega,by omega⟩ s7_143Local15).2
  by_cases h16 : i < 17
  · exact (r78_coverBlock_spec _ _ _ 16 1 i ⟨by omega,by omega⟩ s7_143Local16).2
  by_cases h17 : i < 18
  · exact (r78_coverBlock_spec _ _ _ 17 1 i ⟨by omega,by omega⟩ s7_143Local17).2
  by_cases h18 : i < 19
  · exact (r78_coverBlock_spec _ _ _ 18 1 i ⟨by omega,by omega⟩ s7_143Local18).2
  by_cases h19 : i < 20
  · exact (r78_coverBlock_spec _ _ _ 19 1 i ⟨by omega,by omega⟩ s7_143Local19).2
  exact (r78_coverBlock_spec _ _ _ 20 1 i ⟨by omega,by omega⟩ s7_143Local20).2
theorem s7_143NoCompletion (B : Finset Nat) (hB : B.card=7)
    (hrange : ∀ j∈B,j < 143)
    (hlarge : 2*(7*(7-1)) ≤ directedScore (r78_valPair s7_143Tab) B +
      2*r78_correction 7)
    (a : List Nat) (ha : a∈s7_143Seeds) (hsub : a.toFinset⊆B) : False := by
  unfold s7_143Seeds at ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have h := of_decide_eq_true (List.all_eq_true.mp s7_143RootOK i hi)
  exact r78_coverDag s7_143Tab s7_143Nodes s7_143Cuts s7_143LocalAll B hB hrange hlarge i h hsub
end SunDistinctPowers.EightLocal.R78
