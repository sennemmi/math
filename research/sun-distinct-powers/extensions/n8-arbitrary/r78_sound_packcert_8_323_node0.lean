import r78_sound_packcert_8_323_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_323PackedNode0 : ScalarNode := ⟨[1,7,93],[244,165],[],[]⟩
theorem s8_323PackedNode0Eq : s8_323Nodes[0]! = s8_323PackedNode0 := rfl
theorem s8_323PackedNode0Nodup : s8_323PackedNode0.vs.Nodup := by decide +kernel
theorem s8_323PackedNode0RangeB : (s8_323PackedNode0.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s8_323PackedNode0Bound : r78_exceptBoundOK s8_323Tab s8_323Nodes[0]! s8_323Cuts[0]! = true := by
  change r78_exceptBoundOK s8_323Tab s8_323PackedNode0 3 = true
  decide +kernel
theorem s8_323PackedNode0Links : r78_scalarLinks s8_323Nodes 0 = true := by decide +kernel
theorem s8_323PackedNode0Guard : r78_packExcept 323 s8_323Packed s8_323PackedNode0 3 0 323 = true := by decide +kernel
theorem s8_323PackedNode0Cov (y : Nat) (hy : y < s8_323Tab.d) (ho : y ∉ s8_323Nodes[0]!.vs.toFinset)
    (hs : s8_323Cuts[0]! < r78_cross s8_323Tab s8_323Nodes[0]!.vs.toFinset y) :
    y ∈ s8_323Nodes[0]!.ys ∨ y ∈ s8_323Nodes[0]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s8_323Tab s8_323Nodes[0]!.vs.toFinset y at hs
  rw [s8_323PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_323PackedNode0.vs, a < s8_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_323PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_323Tab s8_323Packed s8_323PackedSpec s8_323PackedNode0 hr s8_323PackedNode0Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_323PackedNode0Guard ho hs

def s8_323PackedNode1 : ScalarNode := ⟨[1,7,139],[4,2],[],[]⟩
theorem s8_323PackedNode1Eq : s8_323Nodes[1]! = s8_323PackedNode1 := rfl
theorem s8_323PackedNode1Nodup : s8_323PackedNode1.vs.Nodup := by decide +kernel
theorem s8_323PackedNode1RangeB : (s8_323PackedNode1.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s8_323PackedNode1Bound : r78_exceptBoundOK s8_323Tab s8_323Nodes[1]! s8_323Cuts[1]! = true := by
  change r78_exceptBoundOK s8_323Tab s8_323PackedNode1 3 = true
  decide +kernel
theorem s8_323PackedNode1Links : r78_scalarLinks s8_323Nodes 1 = true := by decide +kernel
theorem s8_323PackedNode1Guard : r78_packExcept 323 s8_323Packed s8_323PackedNode1 3 0 323 = true := by decide +kernel
theorem s8_323PackedNode1Cov (y : Nat) (hy : y < s8_323Tab.d) (ho : y ∉ s8_323Nodes[1]!.vs.toFinset)
    (hs : s8_323Cuts[1]! < r78_cross s8_323Tab s8_323Nodes[1]!.vs.toFinset y) :
    y ∈ s8_323Nodes[1]!.ys ∨ y ∈ s8_323Nodes[1]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s8_323Tab s8_323Nodes[1]!.vs.toFinset y at hs
  rw [s8_323PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_323PackedNode1.vs, a < s8_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_323PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_323Tab s8_323Packed s8_323PackedSpec s8_323PackedNode1 hr s8_323PackedNode1Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_323PackedNode1Guard ho hs

def s8_323PackedNode2 : ScalarNode := ⟨[1,41,66],[],[],[]⟩
theorem s8_323PackedNode2Eq : s8_323Nodes[2]! = s8_323PackedNode2 := rfl
theorem s8_323PackedNode2Nodup : s8_323PackedNode2.vs.Nodup := by decide +kernel
theorem s8_323PackedNode2RangeB : (s8_323PackedNode2.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s8_323PackedNode2Bound : r78_exceptBoundOK s8_323Tab s8_323Nodes[2]! s8_323Cuts[2]! = true := by
  change r78_exceptBoundOK s8_323Tab s8_323PackedNode2 3 = true
  decide +kernel
theorem s8_323PackedNode2Links : r78_scalarLinks s8_323Nodes 2 = true := by decide +kernel
theorem s8_323PackedNode2Guard : r78_packExcept 323 s8_323Packed s8_323PackedNode2 3 0 323 = true := by decide +kernel
theorem s8_323PackedNode2Cov (y : Nat) (hy : y < s8_323Tab.d) (ho : y ∉ s8_323Nodes[2]!.vs.toFinset)
    (hs : s8_323Cuts[2]! < r78_cross s8_323Tab s8_323Nodes[2]!.vs.toFinset y) :
    y ∈ s8_323Nodes[2]!.ys ∨ y ∈ s8_323Nodes[2]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s8_323Tab s8_323Nodes[2]!.vs.toFinset y at hs
  rw [s8_323PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_323PackedNode2.vs, a < s8_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_323PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_323Tab s8_323Packed s8_323PackedSpec s8_323PackedNode2 hr s8_323PackedNode2Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_323PackedNode2Guard ho hs

def s8_323PackedNode3 : ScalarNode := ⟨[1,66,231],[277,139],[],[]⟩
theorem s8_323PackedNode3Eq : s8_323Nodes[3]! = s8_323PackedNode3 := rfl
theorem s8_323PackedNode3Nodup : s8_323PackedNode3.vs.Nodup := by decide +kernel
theorem s8_323PackedNode3RangeB : (s8_323PackedNode3.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s8_323PackedNode3Bound : r78_exceptBoundOK s8_323Tab s8_323Nodes[3]! s8_323Cuts[3]! = true := by
  change r78_exceptBoundOK s8_323Tab s8_323PackedNode3 3 = true
  decide +kernel
theorem s8_323PackedNode3Links : r78_scalarLinks s8_323Nodes 3 = true := by decide +kernel
theorem s8_323PackedNode3Guard : r78_packExcept 323 s8_323Packed s8_323PackedNode3 3 0 323 = true := by decide +kernel
theorem s8_323PackedNode3Cov (y : Nat) (hy : y < s8_323Tab.d) (ho : y ∉ s8_323Nodes[3]!.vs.toFinset)
    (hs : s8_323Cuts[3]! < r78_cross s8_323Tab s8_323Nodes[3]!.vs.toFinset y) :
    y ∈ s8_323Nodes[3]!.ys ∨ y ∈ s8_323Nodes[3]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s8_323Tab s8_323Nodes[3]!.vs.toFinset y at hs
  rw [s8_323PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_323PackedNode3.vs, a < s8_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_323PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_323Tab s8_323Packed s8_323PackedSpec s8_323PackedNode3 hr s8_323PackedNode3Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_323PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
