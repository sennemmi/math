import r78_sound_packcert_8_319_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_319PackedNode4 : ScalarNode := ⟨[1,7,274],[],[],[]⟩
theorem s8_319PackedNode4Eq : s8_319Nodes[4]! = s8_319PackedNode4 := rfl
theorem s8_319PackedNode4Nodup : s8_319PackedNode4.vs.Nodup := by decide +kernel
theorem s8_319PackedNode4RangeB : (s8_319PackedNode4.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode4Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[4]! s8_319Cuts[4]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode4 4 = true
  decide +kernel
theorem s8_319PackedNode4Links : r78_scalarLinks s8_319Nodes 4 = true := by decide +kernel
theorem s8_319PackedNode4Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode4 4 0 319 = true := by decide +kernel
theorem s8_319PackedNode4Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[4]!.vs.toFinset)
    (hs : s8_319Cuts[4]! < r78_cross s8_319Tab s8_319Nodes[4]!.vs.toFinset y) :
    y ∈ s8_319Nodes[4]!.ys ∨ y ∈ s8_319Nodes[4]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s8_319Tab s8_319Nodes[4]!.vs.toFinset y at hs
  rw [s8_319PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode4.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode4 hr s8_319PackedNode4Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode4Guard ho hs

def s8_319PackedNode5 : ScalarNode := ⟨[1,46,163],[],[],[]⟩
theorem s8_319PackedNode5Eq : s8_319Nodes[5]! = s8_319PackedNode5 := rfl
theorem s8_319PackedNode5Nodup : s8_319PackedNode5.vs.Nodup := by decide +kernel
theorem s8_319PackedNode5RangeB : (s8_319PackedNode5.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode5Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[5]! s8_319Cuts[5]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode5 4 = true
  decide +kernel
theorem s8_319PackedNode5Links : r78_scalarLinks s8_319Nodes 5 = true := by decide +kernel
theorem s8_319PackedNode5Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode5 4 0 319 = true := by decide +kernel
theorem s8_319PackedNode5Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[5]!.vs.toFinset)
    (hs : s8_319Cuts[5]! < r78_cross s8_319Tab s8_319Nodes[5]!.vs.toFinset y) :
    y ∈ s8_319Nodes[5]!.ys ∨ y ∈ s8_319Nodes[5]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s8_319Tab s8_319Nodes[5]!.vs.toFinset y at hs
  rw [s8_319PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode5.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode5 hr s8_319PackedNode5Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode5Guard ho hs

def s8_319PackedNode6 : ScalarNode := ⟨[1,46,241],[],[],[]⟩
theorem s8_319PackedNode6Eq : s8_319Nodes[6]! = s8_319PackedNode6 := rfl
theorem s8_319PackedNode6Nodup : s8_319PackedNode6.vs.Nodup := by decide +kernel
theorem s8_319PackedNode6RangeB : (s8_319PackedNode6.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode6Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[6]! s8_319Cuts[6]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode6 4 = true
  decide +kernel
theorem s8_319PackedNode6Links : r78_scalarLinks s8_319Nodes 6 = true := by decide +kernel
theorem s8_319PackedNode6Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode6 4 0 319 = true := by decide +kernel
theorem s8_319PackedNode6Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[6]!.vs.toFinset)
    (hs : s8_319Cuts[6]! < r78_cross s8_319Tab s8_319Nodes[6]!.vs.toFinset y) :
    y ∈ s8_319Nodes[6]!.ys ∨ y ∈ s8_319Nodes[6]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s8_319Tab s8_319Nodes[6]!.vs.toFinset y at hs
  rw [s8_319PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode6.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode6 hr s8_319PackedNode6Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode6Guard ho hs

def s8_319PackedNode7 : ScalarNode := ⟨[1,92,163],[],[],[]⟩
theorem s8_319PackedNode7Eq : s8_319Nodes[7]! = s8_319PackedNode7 := rfl
theorem s8_319PackedNode7Nodup : s8_319PackedNode7.vs.Nodup := by decide +kernel
theorem s8_319PackedNode7RangeB : (s8_319PackedNode7.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode7Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[7]! s8_319Cuts[7]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode7 4 = true
  decide +kernel
theorem s8_319PackedNode7Links : r78_scalarLinks s8_319Nodes 7 = true := by decide +kernel
theorem s8_319PackedNode7Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode7 4 0 319 = true := by decide +kernel
theorem s8_319PackedNode7Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[7]!.vs.toFinset)
    (hs : s8_319Cuts[7]! < r78_cross s8_319Tab s8_319Nodes[7]!.vs.toFinset y) :
    y ∈ s8_319Nodes[7]!.ys ∨ y ∈ s8_319Nodes[7]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s8_319Tab s8_319Nodes[7]!.vs.toFinset y at hs
  rw [s8_319PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode7.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode7 hr s8_319PackedNode7Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
