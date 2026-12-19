import r78_sound_packcert_7_323_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_323PackedNode0 : ScalarNode := ⟨[1,7,93],[165],[],[]⟩
theorem s7_323PackedNode0Eq : s7_323Nodes[0]! = s7_323PackedNode0 := rfl
theorem s7_323PackedNode0Nodup : s7_323PackedNode0.vs.Nodup := by decide +kernel
theorem s7_323PackedNode0RangeB : (s7_323PackedNode0.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s7_323PackedNode0Bound : r78_exceptBoundOK s7_323Tab s7_323Nodes[0]! s7_323Cuts[0]! = true := by
  change r78_exceptBoundOK s7_323Tab s7_323PackedNode0 3 = true
  decide +kernel
theorem s7_323PackedNode0Links : r78_scalarLinks s7_323Nodes 0 = true := by decide +kernel
theorem s7_323PackedNode0Guard : r78_packExcept 323 s7_323Packed s7_323PackedNode0 3 0 323 = true := by decide +kernel
theorem s7_323PackedNode0Cov (y : Nat) (hy : y < s7_323Tab.d) (ho : y ∉ s7_323Nodes[0]!.vs.toFinset)
    (hs : s7_323Cuts[0]! < r78_cross s7_323Tab s7_323Nodes[0]!.vs.toFinset y) :
    y ∈ s7_323Nodes[0]!.ys ∨ y ∈ s7_323Nodes[0]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s7_323Tab s7_323Nodes[0]!.vs.toFinset y at hs
  rw [s7_323PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_323PackedNode0.vs, a < s7_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_323PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_323Tab s7_323Packed s7_323PackedSpec s7_323PackedNode0 hr s7_323PackedNode0Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_323PackedNode0Guard ho hs

def s7_323PackedNode1 : ScalarNode := ⟨[1,7,139],[2],[],[]⟩
theorem s7_323PackedNode1Eq : s7_323Nodes[1]! = s7_323PackedNode1 := rfl
theorem s7_323PackedNode1Nodup : s7_323PackedNode1.vs.Nodup := by decide +kernel
theorem s7_323PackedNode1RangeB : (s7_323PackedNode1.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s7_323PackedNode1Bound : r78_exceptBoundOK s7_323Tab s7_323Nodes[1]! s7_323Cuts[1]! = true := by
  change r78_exceptBoundOK s7_323Tab s7_323PackedNode1 3 = true
  decide +kernel
theorem s7_323PackedNode1Links : r78_scalarLinks s7_323Nodes 1 = true := by decide +kernel
theorem s7_323PackedNode1Guard : r78_packExcept 323 s7_323Packed s7_323PackedNode1 3 0 323 = true := by decide +kernel
theorem s7_323PackedNode1Cov (y : Nat) (hy : y < s7_323Tab.d) (ho : y ∉ s7_323Nodes[1]!.vs.toFinset)
    (hs : s7_323Cuts[1]! < r78_cross s7_323Tab s7_323Nodes[1]!.vs.toFinset y) :
    y ∈ s7_323Nodes[1]!.ys ∨ y ∈ s7_323Nodes[1]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s7_323Tab s7_323Nodes[1]!.vs.toFinset y at hs
  rw [s7_323PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_323PackedNode1.vs, a < s7_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_323PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_323Tab s7_323Packed s7_323PackedSpec s7_323PackedNode1 hr s7_323PackedNode1Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_323PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
