import r78_sound_packcert_7_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_247PackedNode0 : ScalarNode := ⟨[1,6,36],[18,12,3,2],[],[]⟩
theorem s7_247PackedNode0Eq : s7_247Nodes[0]! = s7_247PackedNode0 := rfl
theorem s7_247PackedNode0Nodup : s7_247PackedNode0.vs.Nodup := by decide +kernel
theorem s7_247PackedNode0RangeB : (s7_247PackedNode0.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s7_247PackedNode0Bound : r78_exceptBoundOK s7_247Tab s7_247Nodes[0]! s7_247Cuts[0]! = true := by
  change r78_exceptBoundOK s7_247Tab s7_247PackedNode0 3 = true
  decide +kernel
theorem s7_247PackedNode0Links : r78_scalarLinks s7_247Nodes 0 = true := by decide +kernel
theorem s7_247PackedNode0Guard : r78_packExcept 247 s7_247Packed s7_247PackedNode0 3 0 247 = true := by decide +kernel
theorem s7_247PackedNode0Cov (y : Nat) (hy : y < s7_247Tab.d) (ho : y ∉ s7_247Nodes[0]!.vs.toFinset)
    (hs : s7_247Cuts[0]! < r78_cross s7_247Tab s7_247Nodes[0]!.vs.toFinset y) :
    y ∈ s7_247Nodes[0]!.ys ∨ y ∈ s7_247Nodes[0]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s7_247Tab s7_247Nodes[0]!.vs.toFinset y at hs
  rw [s7_247PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_247PackedNode0.vs, a < s7_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_247PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_247Tab s7_247Packed s7_247PackedSpec s7_247PackedNode0 hr s7_247PackedNode0Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_247PackedNode0Guard ho hs

def s7_247PackedNode1 : ScalarNode := ⟨[1,6,42],[3,2],[],[]⟩
theorem s7_247PackedNode1Eq : s7_247Nodes[1]! = s7_247PackedNode1 := rfl
theorem s7_247PackedNode1Nodup : s7_247PackedNode1.vs.Nodup := by decide +kernel
theorem s7_247PackedNode1RangeB : (s7_247PackedNode1.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s7_247PackedNode1Bound : r78_exceptBoundOK s7_247Tab s7_247Nodes[1]! s7_247Cuts[1]! = true := by
  change r78_exceptBoundOK s7_247Tab s7_247PackedNode1 3 = true
  decide +kernel
theorem s7_247PackedNode1Links : r78_scalarLinks s7_247Nodes 1 = true := by decide +kernel
theorem s7_247PackedNode1Guard : r78_packExcept 247 s7_247Packed s7_247PackedNode1 3 0 247 = true := by decide +kernel
theorem s7_247PackedNode1Cov (y : Nat) (hy : y < s7_247Tab.d) (ho : y ∉ s7_247Nodes[1]!.vs.toFinset)
    (hs : s7_247Cuts[1]! < r78_cross s7_247Tab s7_247Nodes[1]!.vs.toFinset y) :
    y ∈ s7_247Nodes[1]!.ys ∨ y ∈ s7_247Nodes[1]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s7_247Tab s7_247Nodes[1]!.vs.toFinset y at hs
  rw [s7_247PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_247PackedNode1.vs, a < s7_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_247PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_247Tab s7_247Packed s7_247PackedSpec s7_247PackedNode1 hr s7_247PackedNode1Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_247PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
