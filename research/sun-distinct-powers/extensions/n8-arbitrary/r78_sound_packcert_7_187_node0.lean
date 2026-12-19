import r78_sound_packcert_7_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_187PackedNode0 : ScalarNode := ⟨[1,4,134],[126,3,2],[],[]⟩
theorem s7_187PackedNode0Eq : s7_187Nodes[0]! = s7_187PackedNode0 := rfl
theorem s7_187PackedNode0Nodup : s7_187PackedNode0.vs.Nodup := by decide +kernel
theorem s7_187PackedNode0RangeB : (s7_187PackedNode0.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s7_187PackedNode0Bound : r78_exceptBoundOK s7_187Tab s7_187Nodes[0]! s7_187Cuts[0]! = true := by
  change r78_exceptBoundOK s7_187Tab s7_187PackedNode0 3 = true
  decide +kernel
theorem s7_187PackedNode0Links : r78_scalarLinks s7_187Nodes 0 = true := by decide +kernel
theorem s7_187PackedNode0Guard : r78_packExcept 187 s7_187Packed s7_187PackedNode0 3 0 187 = true := by decide +kernel
theorem s7_187PackedNode0Cov (y : Nat) (hy : y < s7_187Tab.d) (ho : y ∉ s7_187Nodes[0]!.vs.toFinset)
    (hs : s7_187Cuts[0]! < r78_cross s7_187Tab s7_187Nodes[0]!.vs.toFinset y) :
    y ∈ s7_187Nodes[0]!.ys ∨ y ∈ s7_187Nodes[0]!.children.map Prod.fst := by
  change y < 187 at hy
  change 3 < r78_cross s7_187Tab s7_187Nodes[0]!.vs.toFinset y at hs
  rw [s7_187PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_187PackedNode0.vs, a < s7_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_187PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_187Tab s7_187Packed s7_187PackedSpec s7_187PackedNode0 hr s7_187PackedNode0Nodup
      (P:=3) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_187PackedNode0Guard ho hs

def s7_187PackedNode1 : ScalarNode := ⟨[1,7,134],[127,67,14,3],[],[]⟩
theorem s7_187PackedNode1Eq : s7_187Nodes[1]! = s7_187PackedNode1 := rfl
theorem s7_187PackedNode1Nodup : s7_187PackedNode1.vs.Nodup := by decide +kernel
theorem s7_187PackedNode1RangeB : (s7_187PackedNode1.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s7_187PackedNode1Bound : r78_exceptBoundOK s7_187Tab s7_187Nodes[1]! s7_187Cuts[1]! = true := by
  change r78_exceptBoundOK s7_187Tab s7_187PackedNode1 3 = true
  decide +kernel
theorem s7_187PackedNode1Links : r78_scalarLinks s7_187Nodes 1 = true := by decide +kernel
theorem s7_187PackedNode1Guard : r78_packExcept 187 s7_187Packed s7_187PackedNode1 3 0 187 = true := by decide +kernel
theorem s7_187PackedNode1Cov (y : Nat) (hy : y < s7_187Tab.d) (ho : y ∉ s7_187Nodes[1]!.vs.toFinset)
    (hs : s7_187Cuts[1]! < r78_cross s7_187Tab s7_187Nodes[1]!.vs.toFinset y) :
    y ∈ s7_187Nodes[1]!.ys ∨ y ∈ s7_187Nodes[1]!.children.map Prod.fst := by
  change y < 187 at hy
  change 3 < r78_cross s7_187Tab s7_187Nodes[1]!.vs.toFinset y at hs
  rw [s7_187PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_187PackedNode1.vs, a < s7_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_187PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_187Tab s7_187Packed s7_187PackedSpec s7_187PackedNode1 hr s7_187PackedNode1Nodup
      (P:=3) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_187PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
