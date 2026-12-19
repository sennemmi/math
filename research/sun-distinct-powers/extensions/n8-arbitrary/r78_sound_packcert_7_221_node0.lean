import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode0 : ScalarNode := ⟨[1,5,64],[190,113,3,2],[],[]⟩
theorem s7_221PackedNode0Eq : s7_221Nodes[0]! = s7_221PackedNode0 := rfl
theorem s7_221PackedNode0Nodup : s7_221PackedNode0.vs.Nodup := by decide +kernel
theorem s7_221PackedNode0RangeB : (s7_221PackedNode0.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode0Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[0]! s7_221Cuts[0]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode0 3 = true
  decide +kernel
theorem s7_221PackedNode0Links : r78_scalarLinks s7_221Nodes 0 = true := by decide +kernel
theorem s7_221PackedNode0Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode0 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode0Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[0]!.vs.toFinset)
    (hs : s7_221Cuts[0]! < r78_cross s7_221Tab s7_221Nodes[0]!.vs.toFinset y) :
    y ∈ s7_221Nodes[0]!.ys ∨ y ∈ s7_221Nodes[0]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[0]!.vs.toFinset y at hs
  rw [s7_221PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode0.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode0 hr s7_221PackedNode0Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode0Guard ho hs

def s7_221PackedNode1 : ScalarNode := ⟨[1,5,190],[149,113,64,2],[],[]⟩
theorem s7_221PackedNode1Eq : s7_221Nodes[1]! = s7_221PackedNode1 := rfl
theorem s7_221PackedNode1Nodup : s7_221PackedNode1.vs.Nodup := by decide +kernel
theorem s7_221PackedNode1RangeB : (s7_221PackedNode1.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode1Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[1]! s7_221Cuts[1]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode1 3 = true
  decide +kernel
theorem s7_221PackedNode1Links : r78_scalarLinks s7_221Nodes 1 = true := by decide +kernel
theorem s7_221PackedNode1Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode1 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode1Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[1]!.vs.toFinset)
    (hs : s7_221Cuts[1]! < r78_cross s7_221Tab s7_221Nodes[1]!.vs.toFinset y) :
    y ∈ s7_221Nodes[1]!.ys ∨ y ∈ s7_221Nodes[1]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[1]!.vs.toFinset y at hs
  rw [s7_221PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode1.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode1 hr s7_221PackedNode1Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
