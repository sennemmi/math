import r78_sound_packcert_8_403_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_403PackedNode0 : ScalarNode := ⟨[1,51,137],[270,135,4,2],[],[]⟩
theorem s8_403PackedNode0Eq : s8_403Nodes[0]! = s8_403PackedNode0 := rfl
theorem s8_403PackedNode0Nodup : s8_403PackedNode0.vs.Nodup := by decide +kernel
theorem s8_403PackedNode0RangeB : (s8_403PackedNode0.vs.all (fun a => decide (a < 403))) = true := by decide +kernel
theorem s8_403PackedNode0Bound : r78_exceptBoundOK s8_403Tab s8_403Nodes[0]! s8_403Cuts[0]! = true := by
  change r78_exceptBoundOK s8_403Tab s8_403PackedNode0 3 = true
  decide +kernel
theorem s8_403PackedNode0Links : r78_scalarLinks s8_403Nodes 0 = true := by decide +kernel
theorem s8_403PackedNode0Guard : r78_packExcept 403 s8_403Packed s8_403PackedNode0 3 0 403 = true := by decide +kernel
theorem s8_403PackedNode0Cov (y : Nat) (hy : y < s8_403Tab.d) (ho : y ∉ s8_403Nodes[0]!.vs.toFinset)
    (hs : s8_403Cuts[0]! < r78_cross s8_403Tab s8_403Nodes[0]!.vs.toFinset y) :
    y ∈ s8_403Nodes[0]!.ys ∨ y ∈ s8_403Nodes[0]!.children.map Prod.fst := by
  change y < 403 at hy
  change 3 < r78_cross s8_403Tab s8_403Nodes[0]!.vs.toFinset y at hs
  rw [s8_403PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_403PackedNode0.vs, a < s8_403Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_403PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_403Tab s8_403Packed s8_403PackedSpec s8_403PackedNode0 hr s8_403PackedNode0Nodup
      (P:=3) (lo:=0) (len:=403) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_403PackedNode0Guard ho hs

def s8_403PackedNode1 : ScalarNode := ⟨[1,51,271],[315,278,227,139],[],[]⟩
theorem s8_403PackedNode1Eq : s8_403Nodes[1]! = s8_403PackedNode1 := rfl
theorem s8_403PackedNode1Nodup : s8_403PackedNode1.vs.Nodup := by decide +kernel
theorem s8_403PackedNode1RangeB : (s8_403PackedNode1.vs.all (fun a => decide (a < 403))) = true := by decide +kernel
theorem s8_403PackedNode1Bound : r78_exceptBoundOK s8_403Tab s8_403Nodes[1]! s8_403Cuts[1]! = true := by
  change r78_exceptBoundOK s8_403Tab s8_403PackedNode1 3 = true
  decide +kernel
theorem s8_403PackedNode1Links : r78_scalarLinks s8_403Nodes 1 = true := by decide +kernel
theorem s8_403PackedNode1Guard : r78_packExcept 403 s8_403Packed s8_403PackedNode1 3 0 403 = true := by decide +kernel
theorem s8_403PackedNode1Cov (y : Nat) (hy : y < s8_403Tab.d) (ho : y ∉ s8_403Nodes[1]!.vs.toFinset)
    (hs : s8_403Cuts[1]! < r78_cross s8_403Tab s8_403Nodes[1]!.vs.toFinset y) :
    y ∈ s8_403Nodes[1]!.ys ∨ y ∈ s8_403Nodes[1]!.children.map Prod.fst := by
  change y < 403 at hy
  change 3 < r78_cross s8_403Tab s8_403Nodes[1]!.vs.toFinset y at hs
  rw [s8_403PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_403PackedNode1.vs, a < s8_403Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_403PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_403Tab s8_403Packed s8_403PackedSpec s8_403PackedNode1 hr s8_403PackedNode1Nodup
      (P:=3) (lo:=0) (len:=403) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_403PackedNode1Guard ho hs

def s8_403PackedNode2 : ScalarNode := ⟨[1,82,353],[],[],[]⟩
theorem s8_403PackedNode2Eq : s8_403Nodes[2]! = s8_403PackedNode2 := rfl
theorem s8_403PackedNode2Nodup : s8_403PackedNode2.vs.Nodup := by decide +kernel
theorem s8_403PackedNode2RangeB : (s8_403PackedNode2.vs.all (fun a => decide (a < 403))) = true := by decide +kernel
theorem s8_403PackedNode2Bound : r78_exceptBoundOK s8_403Tab s8_403Nodes[2]! s8_403Cuts[2]! = true := by
  change r78_exceptBoundOK s8_403Tab s8_403PackedNode2 4 = true
  decide +kernel
theorem s8_403PackedNode2Links : r78_scalarLinks s8_403Nodes 2 = true := by decide +kernel
theorem s8_403PackedNode2Guard : r78_packExcept 403 s8_403Packed s8_403PackedNode2 4 0 403 = true := by decide +kernel
theorem s8_403PackedNode2Cov (y : Nat) (hy : y < s8_403Tab.d) (ho : y ∉ s8_403Nodes[2]!.vs.toFinset)
    (hs : s8_403Cuts[2]! < r78_cross s8_403Tab s8_403Nodes[2]!.vs.toFinset y) :
    y ∈ s8_403Nodes[2]!.ys ∨ y ∈ s8_403Nodes[2]!.children.map Prod.fst := by
  change y < 403 at hy
  change 4 < r78_cross s8_403Tab s8_403Nodes[2]!.vs.toFinset y at hs
  rw [s8_403PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_403PackedNode2.vs, a < s8_403Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_403PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_403Tab s8_403Packed s8_403PackedSpec s8_403PackedNode2 hr s8_403PackedNode2Nodup
      (P:=4) (lo:=0) (len:=403) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_403PackedNode2Guard ho hs

end SunDistinctPowers.EightLocal.R78
