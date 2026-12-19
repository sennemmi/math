import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode4 : ScalarNode := ⟨[1,4,8,32],[95,16,3,2],[],[]⟩
theorem s8_253PackedNode4Eq : s8_253Nodes[4]! = s8_253PackedNode4 := rfl
theorem s8_253PackedNode4Nodup : s8_253PackedNode4.vs.Nodup := by decide +kernel
theorem s8_253PackedNode4RangeB : (s8_253PackedNode4.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode4Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[4]! s8_253Cuts[4]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode4 5 = true
  decide +kernel
theorem s8_253PackedNode4Links : r78_scalarLinks s8_253Nodes 4 = true := by decide +kernel
theorem s8_253PackedNode4Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode4 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode4Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[4]!.vs.toFinset)
    (hs : s8_253Cuts[4]! < r78_cross s8_253Tab s8_253Nodes[4]!.vs.toFinset y) :
    y ∈ s8_253Nodes[4]!.ys ∨ y ∈ s8_253Nodes[4]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[4]!.vs.toFinset y at hs
  rw [s8_253PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode4.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode4 hr s8_253PackedNode4Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode4Guard ho hs

def s8_253PackedNode5 : ScalarNode := ⟨[1,4,32],[3],[],[(128,2),(127,3),(8,4)]⟩
theorem s8_253PackedNode5Eq : s8_253Nodes[5]! = s8_253PackedNode5 := rfl
theorem s8_253PackedNode5Nodup : s8_253PackedNode5.vs.Nodup := by decide +kernel
theorem s8_253PackedNode5RangeB : (s8_253PackedNode5.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode5Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[5]! s8_253Cuts[5]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode5 4 = true
  decide +kernel
theorem s8_253PackedNode5Links : r78_scalarLinks s8_253Nodes 5 = true := by decide +kernel
theorem s8_253PackedNode5Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode5 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode5Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[5]!.vs.toFinset)
    (hs : s8_253Cuts[5]! < r78_cross s8_253Tab s8_253Nodes[5]!.vs.toFinset y) :
    y ∈ s8_253Nodes[5]!.ys ∨ y ∈ s8_253Nodes[5]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[5]!.vs.toFinset y at hs
  rw [s8_253PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode5.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode5 hr s8_253PackedNode5Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode5Guard ho hs

def s8_253PackedNode6 : ScalarNode := ⟨[1,4,87,95,170,174],[8,2],[],[]⟩
theorem s8_253PackedNode6Eq : s8_253Nodes[6]! = s8_253PackedNode6 := rfl
theorem s8_253PackedNode6Nodup : s8_253PackedNode6.vs.Nodup := by decide +kernel
theorem s8_253PackedNode6RangeB : (s8_253PackedNode6.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode6Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[6]! s8_253Cuts[6]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode6 8 = true
  decide +kernel
theorem s8_253PackedNode6Links : r78_scalarLinks s8_253Nodes 6 = true := by decide +kernel
theorem s8_253PackedNode6Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode6 8 0 253 = true := by decide +kernel
theorem s8_253PackedNode6Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[6]!.vs.toFinset)
    (hs : s8_253Cuts[6]! < r78_cross s8_253Tab s8_253Nodes[6]!.vs.toFinset y) :
    y ∈ s8_253Nodes[6]!.ys ∨ y ∈ s8_253Nodes[6]!.children.map Prod.fst := by
  change y < 253 at hy
  change 8 < r78_cross s8_253Tab s8_253Nodes[6]!.vs.toFinset y at hs
  rw [s8_253PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode6.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode6 hr s8_253PackedNode6Nodup
      (P:=8) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode6Guard ho hs

def s8_253PackedNode7 : ScalarNode := ⟨[1,4,87,95,170],[8,2,85],[],[(174,6)]⟩
theorem s8_253PackedNode7Eq : s8_253Nodes[7]! = s8_253PackedNode7 := rfl
theorem s8_253PackedNode7Nodup : s8_253PackedNode7.vs.Nodup := by decide +kernel
theorem s8_253PackedNode7RangeB : (s8_253PackedNode7.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode7Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[7]! s8_253Cuts[7]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode7 6 = true
  decide +kernel
theorem s8_253PackedNode7Links : r78_scalarLinks s8_253Nodes 7 = true := by decide +kernel
theorem s8_253PackedNode7Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode7 6 0 253 = true := by decide +kernel
theorem s8_253PackedNode7Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[7]!.vs.toFinset)
    (hs : s8_253Cuts[7]! < r78_cross s8_253Tab s8_253Nodes[7]!.vs.toFinset y) :
    y ∈ s8_253Nodes[7]!.ys ∨ y ∈ s8_253Nodes[7]!.children.map Prod.fst := by
  change y < 253 at hy
  change 6 < r78_cross s8_253Tab s8_253Nodes[7]!.vs.toFinset y at hs
  rw [s8_253PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode7.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode7 hr s8_253PackedNode7Nodup
      (P:=6) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
