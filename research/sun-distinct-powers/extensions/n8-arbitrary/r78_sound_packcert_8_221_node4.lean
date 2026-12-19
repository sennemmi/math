import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode4 : ScalarNode := ⟨[1,4,28],[3],[],[(112,2),(111,3)]⟩
theorem s8_221PackedNode4Eq : s8_221Nodes[4]! = s8_221PackedNode4 := rfl
theorem s8_221PackedNode4Nodup : s8_221PackedNode4.vs.Nodup := by decide +kernel
theorem s8_221PackedNode4RangeB : (s8_221PackedNode4.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode4Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[4]! s8_221Cuts[4]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode4 4 = true
  decide +kernel
theorem s8_221PackedNode4Links : r78_scalarLinks s8_221Nodes 4 = true := by decide +kernel
theorem s8_221PackedNode4Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode4 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode4Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[4]!.vs.toFinset)
    (hs : s8_221Cuts[4]! < r78_cross s8_221Tab s8_221Nodes[4]!.vs.toFinset y) :
    y ∈ s8_221Nodes[4]!.ys ∨ y ∈ s8_221Nodes[4]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[4]!.vs.toFinset y at hs
  rw [s8_221PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode4.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode4 hr s8_221PackedNode4Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode4Guard ho hs

def s8_221PackedNode5 : ScalarNode := ⟨[1,4,8,32],[158,16,3,2],[],[]⟩
theorem s8_221PackedNode5Eq : s8_221Nodes[5]! = s8_221PackedNode5 := rfl
theorem s8_221PackedNode5Nodup : s8_221PackedNode5.vs.Nodup := by decide +kernel
theorem s8_221PackedNode5RangeB : (s8_221PackedNode5.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode5Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[5]! s8_221Cuts[5]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode5 5 = true
  decide +kernel
theorem s8_221PackedNode5Links : r78_scalarLinks s8_221Nodes 5 = true := by decide +kernel
theorem s8_221PackedNode5Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode5 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode5Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[5]!.vs.toFinset)
    (hs : s8_221Cuts[5]! < r78_cross s8_221Tab s8_221Nodes[5]!.vs.toFinset y) :
    y ∈ s8_221Nodes[5]!.ys ∨ y ∈ s8_221Nodes[5]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[5]!.vs.toFinset y at hs
  rw [s8_221PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode5.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode5 hr s8_221PackedNode5Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode5Guard ho hs

def s8_221PackedNode6 : ScalarNode := ⟨[1,4,32],[3],[],[(8,5)]⟩
theorem s8_221PackedNode6Eq : s8_221Nodes[6]! = s8_221PackedNode6 := rfl
theorem s8_221PackedNode6Nodup : s8_221PackedNode6.vs.Nodup := by decide +kernel
theorem s8_221PackedNode6RangeB : (s8_221PackedNode6.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode6Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[6]! s8_221Cuts[6]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode6 4 = true
  decide +kernel
theorem s8_221PackedNode6Links : r78_scalarLinks s8_221Nodes 6 = true := by decide +kernel
theorem s8_221PackedNode6Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode6 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode6Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[6]!.vs.toFinset)
    (hs : s8_221Cuts[6]! < r78_cross s8_221Tab s8_221Nodes[6]!.vs.toFinset y) :
    y ∈ s8_221Nodes[6]!.ys ∨ y ∈ s8_221Nodes[6]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[6]!.vs.toFinset y at hs
  rw [s8_221PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode6.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode6 hr s8_221PackedNode6Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode6Guard ho hs

def s8_221PackedNode7 : ScalarNode := ⟨[1,4,83,111],[166,75,28,2],[],[]⟩
theorem s8_221PackedNode7Eq : s8_221Nodes[7]! = s8_221PackedNode7 := rfl
theorem s8_221PackedNode7Nodup : s8_221PackedNode7.vs.Nodup := by decide +kernel
theorem s8_221PackedNode7RangeB : (s8_221PackedNode7.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode7Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[7]! s8_221Cuts[7]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode7 5 = true
  decide +kernel
theorem s8_221PackedNode7Links : r78_scalarLinks s8_221Nodes 7 = true := by decide +kernel
theorem s8_221PackedNode7Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode7 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode7Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[7]!.vs.toFinset)
    (hs : s8_221Cuts[7]! < r78_cross s8_221Tab s8_221Nodes[7]!.vs.toFinset y) :
    y ∈ s8_221Nodes[7]!.ys ∨ y ∈ s8_221Nodes[7]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[7]!.vs.toFinset y at hs
  rw [s8_221PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode7.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode7 hr s8_221PackedNode7Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
