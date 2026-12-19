import r78_sound_packcert_7_319_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_319PackedNode0 : ScalarNode := ⟨[1,7,92],[274,163,3,2],[],[]⟩
theorem s7_319PackedNode0Eq : s7_319Nodes[0]! = s7_319PackedNode0 := rfl
theorem s7_319PackedNode0Nodup : s7_319PackedNode0.vs.Nodup := by decide +kernel
theorem s7_319PackedNode0RangeB : (s7_319PackedNode0.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s7_319PackedNode0Bound : r78_exceptBoundOK s7_319Tab s7_319Nodes[0]! s7_319Cuts[0]! = true := by
  change r78_exceptBoundOK s7_319Tab s7_319PackedNode0 3 = true
  decide +kernel
theorem s7_319PackedNode0Links : r78_scalarLinks s7_319Nodes 0 = true := by decide +kernel
theorem s7_319PackedNode0Guard : r78_packExcept 319 s7_319Packed s7_319PackedNode0 3 0 319 = true := by decide +kernel
theorem s7_319PackedNode0Cov (y : Nat) (hy : y < s7_319Tab.d) (ho : y ∉ s7_319Nodes[0]!.vs.toFinset)
    (hs : s7_319Cuts[0]! < r78_cross s7_319Tab s7_319Nodes[0]!.vs.toFinset y) :
    y ∈ s7_319Nodes[0]!.ys ∨ y ∈ s7_319Nodes[0]!.children.map Prod.fst := by
  change y < 319 at hy
  change 3 < r78_cross s7_319Tab s7_319Nodes[0]!.vs.toFinset y at hs
  rw [s7_319PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_319PackedNode0.vs, a < s7_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_319PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_319Tab s7_319Packed s7_319PackedSpec s7_319PackedNode0 hr s7_319PackedNode0Nodup
      (P:=3) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_319PackedNode0Guard ho hs

def s7_319PackedNode1 : ScalarNode := ⟨[1,7,274],[215,163,92,2],[],[]⟩
theorem s7_319PackedNode1Eq : s7_319Nodes[1]! = s7_319PackedNode1 := rfl
theorem s7_319PackedNode1Nodup : s7_319PackedNode1.vs.Nodup := by decide +kernel
theorem s7_319PackedNode1RangeB : (s7_319PackedNode1.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s7_319PackedNode1Bound : r78_exceptBoundOK s7_319Tab s7_319Nodes[1]! s7_319Cuts[1]! = true := by
  change r78_exceptBoundOK s7_319Tab s7_319PackedNode1 3 = true
  decide +kernel
theorem s7_319PackedNode1Links : r78_scalarLinks s7_319Nodes 1 = true := by decide +kernel
theorem s7_319PackedNode1Guard : r78_packExcept 319 s7_319Packed s7_319PackedNode1 3 0 319 = true := by decide +kernel
theorem s7_319PackedNode1Cov (y : Nat) (hy : y < s7_319Tab.d) (ho : y ∉ s7_319Nodes[1]!.vs.toFinset)
    (hs : s7_319Cuts[1]! < r78_cross s7_319Tab s7_319Nodes[1]!.vs.toFinset y) :
    y ∈ s7_319Nodes[1]!.ys ∨ y ∈ s7_319Nodes[1]!.children.map Prod.fst := by
  change y < 319 at hy
  change 3 < r78_cross s7_319Tab s7_319Nodes[1]!.vs.toFinset y at hs
  rw [s7_319PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_319PackedNode1.vs, a < s7_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_319PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_319Tab s7_319Packed s7_319PackedSpec s7_319PackedNode1 hr s7_319PackedNode1Nodup
      (P:=3) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_319PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
