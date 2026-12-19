import r78_sound_packcert_7_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_247PackedNode2 : ScalarNode := ⟨[1,6,106],[3,2],[],[]⟩
theorem s7_247PackedNode2Eq : s7_247Nodes[2]! = s7_247PackedNode2 := rfl
theorem s7_247PackedNode2Nodup : s7_247PackedNode2.vs.Nodup := by decide +kernel
theorem s7_247PackedNode2RangeB : (s7_247PackedNode2.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s7_247PackedNode2Bound : r78_exceptBoundOK s7_247Tab s7_247Nodes[2]! s7_247Cuts[2]! = true := by
  change r78_exceptBoundOK s7_247Tab s7_247PackedNode2 3 = true
  decide +kernel
theorem s7_247PackedNode2Links : r78_scalarLinks s7_247Nodes 2 = true := by decide +kernel
theorem s7_247PackedNode2Guard : r78_packExcept 247 s7_247Packed s7_247PackedNode2 3 0 247 = true := by decide +kernel
theorem s7_247PackedNode2Cov (y : Nat) (hy : y < s7_247Tab.d) (ho : y ∉ s7_247Nodes[2]!.vs.toFinset)
    (hs : s7_247Cuts[2]! < r78_cross s7_247Tab s7_247Nodes[2]!.vs.toFinset y) :
    y ∈ s7_247Nodes[2]!.ys ∨ y ∈ s7_247Nodes[2]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s7_247Tab s7_247Nodes[2]!.vs.toFinset y at hs
  rw [s7_247PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_247PackedNode2.vs, a < s7_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_247PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_247Tab s7_247Packed s7_247PackedSpec s7_247PackedNode2 hr s7_247PackedNode2Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_247PackedNode2Guard ho hs

def s7_247PackedNode3 : ScalarNode := ⟨[1,142,187],[177,125],[],[]⟩
theorem s7_247PackedNode3Eq : s7_247Nodes[3]! = s7_247PackedNode3 := rfl
theorem s7_247PackedNode3Nodup : s7_247PackedNode3.vs.Nodup := by decide +kernel
theorem s7_247PackedNode3RangeB : (s7_247PackedNode3.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s7_247PackedNode3Bound : r78_exceptBoundOK s7_247Tab s7_247Nodes[3]! s7_247Cuts[3]! = true := by
  change r78_exceptBoundOK s7_247Tab s7_247PackedNode3 3 = true
  decide +kernel
theorem s7_247PackedNode3Links : r78_scalarLinks s7_247Nodes 3 = true := by decide +kernel
theorem s7_247PackedNode3Guard : r78_packExcept 247 s7_247Packed s7_247PackedNode3 3 0 247 = true := by decide +kernel
theorem s7_247PackedNode3Cov (y : Nat) (hy : y < s7_247Tab.d) (ho : y ∉ s7_247Nodes[3]!.vs.toFinset)
    (hs : s7_247Cuts[3]! < r78_cross s7_247Tab s7_247Nodes[3]!.vs.toFinset y) :
    y ∈ s7_247Nodes[3]!.ys ∨ y ∈ s7_247Nodes[3]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s7_247Tab s7_247Nodes[3]!.vs.toFinset y at hs
  rw [s7_247PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_247PackedNode3.vs, a < s7_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_247PackedNode3RangeB a ha)
  apply r78_packExcept_spec s7_247Tab s7_247Packed s7_247PackedSpec s7_247PackedNode3 hr s7_247PackedNode3Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_247PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
