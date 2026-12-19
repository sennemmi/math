import r78_sound_packcert_7_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_253PackedNode0 : ScalarNode := ⟨[1,37,52],[145],[],[]⟩
theorem s7_253PackedNode0Eq : s7_253Nodes[0]! = s7_253PackedNode0 := rfl
theorem s7_253PackedNode0Nodup : s7_253PackedNode0.vs.Nodup := by decide +kernel
theorem s7_253PackedNode0RangeB : (s7_253PackedNode0.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s7_253PackedNode0Bound : r78_exceptBoundOK s7_253Tab s7_253Nodes[0]! s7_253Cuts[0]! = true := by
  change r78_exceptBoundOK s7_253Tab s7_253PackedNode0 3 = true
  decide +kernel
theorem s7_253PackedNode0Links : r78_scalarLinks s7_253Nodes 0 = true := by decide +kernel
theorem s7_253PackedNode0Guard : r78_packExcept 253 s7_253Packed s7_253PackedNode0 3 0 253 = true := by decide +kernel
theorem s7_253PackedNode0Cov (y : Nat) (hy : y < s7_253Tab.d) (ho : y ∉ s7_253Nodes[0]!.vs.toFinset)
    (hs : s7_253Cuts[0]! < r78_cross s7_253Tab s7_253Nodes[0]!.vs.toFinset y) :
    y ∈ s7_253Nodes[0]!.ys ∨ y ∈ s7_253Nodes[0]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s7_253Tab s7_253Nodes[0]!.vs.toFinset y at hs
  rw [s7_253PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_253PackedNode0.vs, a < s7_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_253PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_253Tab s7_253Packed s7_253PackedSpec s7_253PackedNode0 hr s7_253PackedNode0Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_253PackedNode0Guard ho hs

def s7_253PackedNode1 : ScalarNode := ⟨[1,37,171],[2],[],[]⟩
theorem s7_253PackedNode1Eq : s7_253Nodes[1]! = s7_253PackedNode1 := rfl
theorem s7_253PackedNode1Nodup : s7_253PackedNode1.vs.Nodup := by decide +kernel
theorem s7_253PackedNode1RangeB : (s7_253PackedNode1.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s7_253PackedNode1Bound : r78_exceptBoundOK s7_253Tab s7_253Nodes[1]! s7_253Cuts[1]! = true := by
  change r78_exceptBoundOK s7_253Tab s7_253PackedNode1 3 = true
  decide +kernel
theorem s7_253PackedNode1Links : r78_scalarLinks s7_253Nodes 1 = true := by decide +kernel
theorem s7_253PackedNode1Guard : r78_packExcept 253 s7_253Packed s7_253PackedNode1 3 0 253 = true := by decide +kernel
theorem s7_253PackedNode1Cov (y : Nat) (hy : y < s7_253Tab.d) (ho : y ∉ s7_253Nodes[1]!.vs.toFinset)
    (hs : s7_253Cuts[1]! < r78_cross s7_253Tab s7_253Nodes[1]!.vs.toFinset y) :
    y ∈ s7_253Nodes[1]!.ys ∨ y ∈ s7_253Nodes[1]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s7_253Tab s7_253Nodes[1]!.vs.toFinset y at hs
  rw [s7_253PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_253PackedNode1.vs, a < s7_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_253PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_253Tab s7_253Packed s7_253PackedSpec s7_253PackedNode1 hr s7_253PackedNode1Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_253PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
