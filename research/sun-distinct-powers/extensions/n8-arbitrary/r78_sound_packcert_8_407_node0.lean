import r78_sound_packcert_8_407_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_407PackedNode0 : ScalarNode := ⟨[1,83,153],[306,205,204,102],[],[]⟩
theorem s8_407PackedNode0Eq : s8_407Nodes[0]! = s8_407PackedNode0 := rfl
theorem s8_407PackedNode0Nodup : s8_407PackedNode0.vs.Nodup := by decide +kernel
theorem s8_407PackedNode0RangeB : (s8_407PackedNode0.vs.all (fun a => decide (a < 407))) = true := by decide +kernel
theorem s8_407PackedNode0Bound : r78_exceptBoundOK s8_407Tab s8_407Nodes[0]! s8_407Cuts[0]! = true := by
  change r78_exceptBoundOK s8_407Tab s8_407PackedNode0 3 = true
  decide +kernel
theorem s8_407PackedNode0Links : r78_scalarLinks s8_407Nodes 0 = true := by decide +kernel
theorem s8_407PackedNode0Guard : r78_packExcept 407 s8_407Packed s8_407PackedNode0 3 0 407 = true := by decide +kernel
theorem s8_407PackedNode0Cov (y : Nat) (hy : y < s8_407Tab.d) (ho : y ∉ s8_407Nodes[0]!.vs.toFinset)
    (hs : s8_407Cuts[0]! < r78_cross s8_407Tab s8_407Nodes[0]!.vs.toFinset y) :
    y ∈ s8_407Nodes[0]!.ys ∨ y ∈ s8_407Nodes[0]!.children.map Prod.fst := by
  change y < 407 at hy
  change 3 < r78_cross s8_407Tab s8_407Nodes[0]!.vs.toFinset y at hs
  rw [s8_407PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_407PackedNode0.vs, a < s8_407Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_407PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_407Tab s8_407Packed s8_407PackedSpec s8_407PackedNode0 hr s8_407PackedNode0Nodup
      (P:=3) (lo:=0) (len:=407) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_407PackedNode0Guard ho hs

def s8_407PackedNode1 : ScalarNode := ⟨[1,83,357],[382,332,191,166],[],[]⟩
theorem s8_407PackedNode1Eq : s8_407Nodes[1]! = s8_407PackedNode1 := rfl
theorem s8_407PackedNode1Nodup : s8_407PackedNode1.vs.Nodup := by decide +kernel
theorem s8_407PackedNode1RangeB : (s8_407PackedNode1.vs.all (fun a => decide (a < 407))) = true := by decide +kernel
theorem s8_407PackedNode1Bound : r78_exceptBoundOK s8_407Tab s8_407Nodes[1]! s8_407Cuts[1]! = true := by
  change r78_exceptBoundOK s8_407Tab s8_407PackedNode1 3 = true
  decide +kernel
theorem s8_407PackedNode1Links : r78_scalarLinks s8_407Nodes 1 = true := by decide +kernel
theorem s8_407PackedNode1Guard : r78_packExcept 407 s8_407Packed s8_407PackedNode1 3 0 407 = true := by decide +kernel
theorem s8_407PackedNode1Cov (y : Nat) (hy : y < s8_407Tab.d) (ho : y ∉ s8_407Nodes[1]!.vs.toFinset)
    (hs : s8_407Cuts[1]! < r78_cross s8_407Tab s8_407Nodes[1]!.vs.toFinset y) :
    y ∈ s8_407Nodes[1]!.ys ∨ y ∈ s8_407Nodes[1]!.children.map Prod.fst := by
  change y < 407 at hy
  change 3 < r78_cross s8_407Tab s8_407Nodes[1]!.vs.toFinset y at hs
  rw [s8_407PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_407PackedNode1.vs, a < s8_407Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_407PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_407Tab s8_407Packed s8_407PackedSpec s8_407PackedNode1 hr s8_407PackedNode1Nodup
      (P:=3) (lo:=0) (len:=407) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_407PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
