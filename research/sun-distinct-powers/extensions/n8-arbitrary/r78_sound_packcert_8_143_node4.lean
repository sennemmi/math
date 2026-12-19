import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode4 : ScalarNode := ⟨[1,3,18],[6],[],[(108,2),(72,3)]⟩
theorem s8_143PackedNode4Eq : s8_143Nodes[4]! = s8_143PackedNode4 := rfl
theorem s8_143PackedNode4Nodup : s8_143PackedNode4.vs.Nodup := by decide +kernel
theorem s8_143PackedNode4RangeB : (s8_143PackedNode4.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode4Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[4]! s8_143Cuts[4]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode4 4 = true
  decide +kernel
theorem s8_143PackedNode4Links : r78_scalarLinks s8_143Nodes 4 = true := by decide +kernel
theorem s8_143PackedNode4Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode4 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode4Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[4]!.vs.toFinset)
    (hs : s8_143Cuts[4]! < r78_cross s8_143Tab s8_143Nodes[4]!.vs.toFinset y) :
    y ∈ s8_143Nodes[4]!.ys ∨ y ∈ s8_143Nodes[4]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[4]!.vs.toFinset y at hs
  rw [s8_143PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode4.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode4 hr s8_143PackedNode4Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode4Guard ho hs

def s8_143PackedNode5 : ScalarNode := ⟨[1,3,4,21],[2,6],[],[]⟩
theorem s8_143PackedNode5Eq : s8_143Nodes[5]! = s8_143PackedNode5 := rfl
theorem s8_143PackedNode5Nodup : s8_143PackedNode5.vs.Nodup := by decide +kernel
theorem s8_143PackedNode5RangeB : (s8_143PackedNode5.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode5Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[5]! s8_143Cuts[5]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode5 5 = true
  decide +kernel
theorem s8_143PackedNode5Links : r78_scalarLinks s8_143Nodes 5 = true := by decide +kernel
theorem s8_143PackedNode5Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode5 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode5Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[5]!.vs.toFinset)
    (hs : s8_143Cuts[5]! < r78_cross s8_143Tab s8_143Nodes[5]!.vs.toFinset y) :
    y ∈ s8_143Nodes[5]!.ys ∨ y ∈ s8_143Nodes[5]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[5]!.vs.toFinset y at hs
  rw [s8_143PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode5.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode5 hr s8_143PackedNode5Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode5Guard ho hs

def s8_143PackedNode6 : ScalarNode := ⟨[1,3,21],[2],[],[(4,5)]⟩
theorem s8_143PackedNode6Eq : s8_143Nodes[6]! = s8_143PackedNode6 := rfl
theorem s8_143PackedNode6Nodup : s8_143PackedNode6.vs.Nodup := by decide +kernel
theorem s8_143PackedNode6RangeB : (s8_143PackedNode6.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode6Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[6]! s8_143Cuts[6]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode6 4 = true
  decide +kernel
theorem s8_143PackedNode6Links : r78_scalarLinks s8_143Nodes 6 = true := by decide +kernel
theorem s8_143PackedNode6Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode6 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode6Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[6]!.vs.toFinset)
    (hs : s8_143Cuts[6]! < r78_cross s8_143Tab s8_143Nodes[6]!.vs.toFinset y) :
    y ∈ s8_143Nodes[6]!.ys ∨ y ∈ s8_143Nodes[6]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[6]!.vs.toFinset y at hs
  rw [s8_143PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode6.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode6 hr s8_143PackedNode6Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode6Guard ho hs

def s8_143PackedNode7 : ScalarNode := ⟨[1,3,24,72],[],[],[]⟩
theorem s8_143PackedNode7Eq : s8_143Nodes[7]! = s8_143PackedNode7 := rfl
theorem s8_143PackedNode7Nodup : s8_143PackedNode7.vs.Nodup := by decide +kernel
theorem s8_143PackedNode7RangeB : (s8_143PackedNode7.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode7Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[7]! s8_143Cuts[7]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode7 6 = true
  decide +kernel
theorem s8_143PackedNode7Links : r78_scalarLinks s8_143Nodes 7 = true := by decide +kernel
theorem s8_143PackedNode7Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode7 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode7Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[7]!.vs.toFinset)
    (hs : s8_143Cuts[7]! < r78_cross s8_143Tab s8_143Nodes[7]!.vs.toFinset y) :
    y ∈ s8_143Nodes[7]!.ys ∨ y ∈ s8_143Nodes[7]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[7]!.vs.toFinset y at hs
  rw [s8_143PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode7.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode7 hr s8_143PackedNode7Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
