import r78_sound_packcert_8_377_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_377PackedNode4 : ScalarNode := ⟨[1,7,236],[283,190,189,95,3],[],[]⟩
theorem s8_377PackedNode4Eq : s8_377Nodes[4]! = s8_377PackedNode4 := rfl
theorem s8_377PackedNode4Nodup : s8_377PackedNode4.vs.Nodup := by decide +kernel
theorem s8_377PackedNode4RangeB : (s8_377PackedNode4.vs.all (fun a => decide (a < 377))) = true := by decide +kernel
theorem s8_377PackedNode4Bound : r78_exceptBoundOK s8_377Tab s8_377Nodes[4]! s8_377Cuts[4]! = true := by
  change r78_exceptBoundOK s8_377Tab s8_377PackedNode4 3 = true
  decide +kernel
theorem s8_377PackedNode4Links : r78_scalarLinks s8_377Nodes 4 = true := by decide +kernel
theorem s8_377PackedNode4Guard : r78_packExcept 377 s8_377Packed s8_377PackedNode4 3 0 377 = true := by decide +kernel
theorem s8_377PackedNode4Cov (y : Nat) (hy : y < s8_377Tab.d) (ho : y ∉ s8_377Nodes[4]!.vs.toFinset)
    (hs : s8_377Cuts[4]! < r78_cross s8_377Tab s8_377Nodes[4]!.vs.toFinset y) :
    y ∈ s8_377Nodes[4]!.ys ∨ y ∈ s8_377Nodes[4]!.children.map Prod.fst := by
  change y < 377 at hy
  change 3 < r78_cross s8_377Tab s8_377Nodes[4]!.vs.toFinset y at hs
  rw [s8_377PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_377PackedNode4.vs, a < s8_377Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_377PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_377Tab s8_377Packed s8_377PackedSpec s8_377PackedNode4 hr s8_377PackedNode4Nodup
      (P:=3) (lo:=0) (len:=377) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_377PackedNode4Guard ho hs

def s8_377PackedNode5 : ScalarNode := ⟨[1,7,270],[256,135,128,28,14],[],[]⟩
theorem s8_377PackedNode5Eq : s8_377Nodes[5]! = s8_377PackedNode5 := rfl
theorem s8_377PackedNode5Nodup : s8_377PackedNode5.vs.Nodup := by decide +kernel
theorem s8_377PackedNode5RangeB : (s8_377PackedNode5.vs.all (fun a => decide (a < 377))) = true := by decide +kernel
theorem s8_377PackedNode5Bound : r78_exceptBoundOK s8_377Tab s8_377Nodes[5]! s8_377Cuts[5]! = true := by
  change r78_exceptBoundOK s8_377Tab s8_377PackedNode5 3 = true
  decide +kernel
theorem s8_377PackedNode5Links : r78_scalarLinks s8_377Nodes 5 = true := by decide +kernel
theorem s8_377PackedNode5Guard : r78_packExcept 377 s8_377Packed s8_377PackedNode5 3 0 377 = true := by decide +kernel
theorem s8_377PackedNode5Cov (y : Nat) (hy : y < s8_377Tab.d) (ho : y ∉ s8_377Nodes[5]!.vs.toFinset)
    (hs : s8_377Cuts[5]! < r78_cross s8_377Tab s8_377Nodes[5]!.vs.toFinset y) :
    y ∈ s8_377Nodes[5]!.ys ∨ y ∈ s8_377Nodes[5]!.children.map Prod.fst := by
  change y < 377 at hy
  change 3 < r78_cross s8_377Tab s8_377Nodes[5]!.vs.toFinset y at hs
  rw [s8_377PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_377PackedNode5.vs, a < s8_377Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_377PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_377Tab s8_377Packed s8_377PackedSpec s8_377PackedNode5 hr s8_377PackedNode5Nodup
      (P:=3) (lo:=0) (len:=377) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_377PackedNode5Guard ho hs

def s8_377PackedNode6 : ScalarNode := ⟨[1,8,64],[],[],[]⟩
theorem s8_377PackedNode6Eq : s8_377Nodes[6]! = s8_377PackedNode6 := rfl
theorem s8_377PackedNode6Nodup : s8_377PackedNode6.vs.Nodup := by decide +kernel
theorem s8_377PackedNode6RangeB : (s8_377PackedNode6.vs.all (fun a => decide (a < 377))) = true := by decide +kernel
theorem s8_377PackedNode6Bound : r78_exceptBoundOK s8_377Tab s8_377Nodes[6]! s8_377Cuts[6]! = true := by
  change r78_exceptBoundOK s8_377Tab s8_377PackedNode6 4 = true
  decide +kernel
theorem s8_377PackedNode6Links : r78_scalarLinks s8_377Nodes 6 = true := by decide +kernel
theorem s8_377PackedNode6Guard : r78_packExcept 377 s8_377Packed s8_377PackedNode6 4 0 377 = true := by decide +kernel
theorem s8_377PackedNode6Cov (y : Nat) (hy : y < s8_377Tab.d) (ho : y ∉ s8_377Nodes[6]!.vs.toFinset)
    (hs : s8_377Cuts[6]! < r78_cross s8_377Tab s8_377Nodes[6]!.vs.toFinset y) :
    y ∈ s8_377Nodes[6]!.ys ∨ y ∈ s8_377Nodes[6]!.children.map Prod.fst := by
  change y < 377 at hy
  change 4 < r78_cross s8_377Tab s8_377Nodes[6]!.vs.toFinset y at hs
  rw [s8_377PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_377PackedNode6.vs, a < s8_377Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_377PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_377Tab s8_377Packed s8_377PackedSpec s8_377PackedNode6 hr s8_377PackedNode6Nodup
      (P:=4) (lo:=0) (len:=377) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_377PackedNode6Guard ho hs

def s8_377PackedNode7 : ScalarNode := ⟨[1,8,162],[4,3,2],[],[]⟩
theorem s8_377PackedNode7Eq : s8_377Nodes[7]! = s8_377PackedNode7 := rfl
theorem s8_377PackedNode7Nodup : s8_377PackedNode7.vs.Nodup := by decide +kernel
theorem s8_377PackedNode7RangeB : (s8_377PackedNode7.vs.all (fun a => decide (a < 377))) = true := by decide +kernel
theorem s8_377PackedNode7Bound : r78_exceptBoundOK s8_377Tab s8_377Nodes[7]! s8_377Cuts[7]! = true := by
  change r78_exceptBoundOK s8_377Tab s8_377PackedNode7 3 = true
  decide +kernel
theorem s8_377PackedNode7Links : r78_scalarLinks s8_377Nodes 7 = true := by decide +kernel
theorem s8_377PackedNode7Guard : r78_packExcept 377 s8_377Packed s8_377PackedNode7 3 0 377 = true := by decide +kernel
theorem s8_377PackedNode7Cov (y : Nat) (hy : y < s8_377Tab.d) (ho : y ∉ s8_377Nodes[7]!.vs.toFinset)
    (hs : s8_377Cuts[7]! < r78_cross s8_377Tab s8_377Nodes[7]!.vs.toFinset y) :
    y ∈ s8_377Nodes[7]!.ys ∨ y ∈ s8_377Nodes[7]!.children.map Prod.fst := by
  change y < 377 at hy
  change 3 < r78_cross s8_377Tab s8_377Nodes[7]!.vs.toFinset y at hs
  rw [s8_377PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_377PackedNode7.vs, a < s8_377Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_377PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_377Tab s8_377Packed s8_377PackedSpec s8_377PackedNode7 hr s8_377PackedNode7Nodup
      (P:=3) (lo:=0) (len:=377) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_377PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
