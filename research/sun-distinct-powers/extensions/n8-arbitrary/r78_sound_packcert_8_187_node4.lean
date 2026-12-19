import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode4 : ScalarNode := ⟨[1,3,24],[4],[],[(141,0),(6,3)]⟩
theorem s8_187PackedNode4Eq : s8_187Nodes[4]! = s8_187PackedNode4 := rfl
theorem s8_187PackedNode4Nodup : s8_187PackedNode4.vs.Nodup := by decide +kernel
theorem s8_187PackedNode4RangeB : (s8_187PackedNode4.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode4Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[4]! s8_187Cuts[4]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode4 4 = true
  decide +kernel
theorem s8_187PackedNode4Links : r78_scalarLinks s8_187Nodes 4 = true := by decide +kernel
theorem s8_187PackedNode4Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode4 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode4Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[4]!.vs.toFinset)
    (hs : s8_187Cuts[4]! < r78_cross s8_187Tab s8_187Nodes[4]!.vs.toFinset y) :
    y ∈ s8_187Nodes[4]!.ys ∨ y ∈ s8_187Nodes[4]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[4]!.vs.toFinset y at hs
  rw [s8_187PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode4.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode4 hr s8_187PackedNode4Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode4Guard ho hs

def s8_187PackedNode5 : ScalarNode := ⟨[1,3,94,95,117,141,164],[47],[],[]⟩
theorem s8_187PackedNode5Eq : s8_187Nodes[5]! = s8_187PackedNode5 := rfl
theorem s8_187PackedNode5Nodup : s8_187PackedNode5.vs.Nodup := by decide +kernel
theorem s8_187PackedNode5RangeB : (s8_187PackedNode5.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode5Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[5]! s8_187Cuts[5]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode5 9 = true
  decide +kernel
theorem s8_187PackedNode5Links : r78_scalarLinks s8_187Nodes 5 = true := by decide +kernel
theorem s8_187PackedNode5Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode5 9 0 187 = true := by decide +kernel
theorem s8_187PackedNode5Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[5]!.vs.toFinset)
    (hs : s8_187Cuts[5]! < r78_cross s8_187Tab s8_187Nodes[5]!.vs.toFinset y) :
    y ∈ s8_187Nodes[5]!.ys ∨ y ∈ s8_187Nodes[5]!.children.map Prod.fst := by
  change y < 187 at hy
  change 9 < r78_cross s8_187Tab s8_187Nodes[5]!.vs.toFinset y at hs
  rw [s8_187PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode5.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode5 hr s8_187PackedNode5Nodup
      (P:=9) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode5Guard ho hs

def s8_187PackedNode6 : ScalarNode := ⟨[1,3,94,117,141,164],[47],[],[(95,5)]⟩
theorem s8_187PackedNode6Eq : s8_187Nodes[6]! = s8_187PackedNode6 := rfl
theorem s8_187PackedNode6Nodup : s8_187PackedNode6.vs.Nodup := by decide +kernel
theorem s8_187PackedNode6RangeB : (s8_187PackedNode6.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode6Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[6]! s8_187Cuts[6]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode6 7 = true
  decide +kernel
theorem s8_187PackedNode6Links : r78_scalarLinks s8_187Nodes 6 = true := by decide +kernel
theorem s8_187PackedNode6Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode6 7 0 187 = true := by decide +kernel
theorem s8_187PackedNode6Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[6]!.vs.toFinset)
    (hs : s8_187Cuts[6]! < r78_cross s8_187Tab s8_187Nodes[6]!.vs.toFinset y) :
    y ∈ s8_187Nodes[6]!.ys ∨ y ∈ s8_187Nodes[6]!.children.map Prod.fst := by
  change y < 187 at hy
  change 7 < r78_cross s8_187Tab s8_187Nodes[6]!.vs.toFinset y at hs
  rw [s8_187PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode6.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode6 hr s8_187PackedNode6Nodup
      (P:=7) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode6Guard ho hs

def s8_187PackedNode7 : ScalarNode := ⟨[1,3,94,117,141],[95,47,2],[],[(164,6)]⟩
theorem s8_187PackedNode7Eq : s8_187Nodes[7]! = s8_187PackedNode7 := rfl
theorem s8_187PackedNode7Nodup : s8_187PackedNode7.vs.Nodup := by decide +kernel
theorem s8_187PackedNode7RangeB : (s8_187PackedNode7.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode7Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[7]! s8_187Cuts[7]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode7 6 = true
  decide +kernel
theorem s8_187PackedNode7Links : r78_scalarLinks s8_187Nodes 7 = true := by decide +kernel
theorem s8_187PackedNode7Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode7 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode7Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[7]!.vs.toFinset)
    (hs : s8_187Cuts[7]! < r78_cross s8_187Tab s8_187Nodes[7]!.vs.toFinset y) :
    y ∈ s8_187Nodes[7]!.ys ∨ y ∈ s8_187Nodes[7]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[7]!.vs.toFinset y at hs
  rw [s8_187PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode7.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode7 hr s8_187PackedNode7Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
