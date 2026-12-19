import r78_sound_packcert_8_299_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_299PackedNode0 : ScalarNode := ⟨[1,5,113],[206,201,103,20,10],[],[]⟩
theorem s8_299PackedNode0Eq : s8_299Nodes[0]! = s8_299PackedNode0 := rfl
theorem s8_299PackedNode0Nodup : s8_299PackedNode0.vs.Nodup := by decide +kernel
theorem s8_299PackedNode0RangeB : (s8_299PackedNode0.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode0Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[0]! s8_299Cuts[0]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode0 3 = true
  decide +kernel
theorem s8_299PackedNode0Links : r78_scalarLinks s8_299Nodes 0 = true := by decide +kernel
theorem s8_299PackedNode0Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode0 3 0 299 = true := by decide +kernel
theorem s8_299PackedNode0Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[0]!.vs.toFinset)
    (hs : s8_299Cuts[0]! < r78_cross s8_299Tab s8_299Nodes[0]!.vs.toFinset y) :
    y ∈ s8_299Nodes[0]!.ys ∨ y ∈ s8_299Nodes[0]!.children.map Prod.fst := by
  change y < 299 at hy
  change 3 < r78_cross s8_299Tab s8_299Nodes[0]!.vs.toFinset y at hs
  rw [s8_299PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode0.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode0 hr s8_299PackedNode0Nodup
      (P:=3) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode0Guard ho hs

def s8_299PackedNode1 : ScalarNode := ⟨[1,5,262],[225,151,150,75,3],[],[]⟩
theorem s8_299PackedNode1Eq : s8_299Nodes[1]! = s8_299PackedNode1 := rfl
theorem s8_299PackedNode1Nodup : s8_299PackedNode1.vs.Nodup := by decide +kernel
theorem s8_299PackedNode1RangeB : (s8_299PackedNode1.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode1Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[1]! s8_299Cuts[1]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode1 3 = true
  decide +kernel
theorem s8_299PackedNode1Links : r78_scalarLinks s8_299Nodes 1 = true := by decide +kernel
theorem s8_299PackedNode1Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode1 3 0 299 = true := by decide +kernel
theorem s8_299PackedNode1Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[1]!.vs.toFinset)
    (hs : s8_299Cuts[1]! < r78_cross s8_299Tab s8_299Nodes[1]!.vs.toFinset y) :
    y ∈ s8_299Nodes[1]!.ys ∨ y ∈ s8_299Nodes[1]!.children.map Prod.fst := by
  change y < 299 at hy
  change 3 < r78_cross s8_299Tab s8_299Nodes[1]!.vs.toFinset y at hs
  rw [s8_299PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode1.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode1 hr s8_299PackedNode1Nodup
      (P:=3) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode1Guard ho hs

def s8_299PackedNode2 : ScalarNode := ⟨[1,8,113],[202,4,2],[],[]⟩
theorem s8_299PackedNode2Eq : s8_299Nodes[2]! = s8_299PackedNode2 := rfl
theorem s8_299PackedNode2Nodup : s8_299PackedNode2.vs.Nodup := by decide +kernel
theorem s8_299PackedNode2RangeB : (s8_299PackedNode2.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode2Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[2]! s8_299Cuts[2]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode2 3 = true
  decide +kernel
theorem s8_299PackedNode2Links : r78_scalarLinks s8_299Nodes 2 = true := by decide +kernel
theorem s8_299PackedNode2Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode2 3 0 299 = true := by decide +kernel
theorem s8_299PackedNode2Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[2]!.vs.toFinset)
    (hs : s8_299Cuts[2]! < r78_cross s8_299Tab s8_299Nodes[2]!.vs.toFinset y) :
    y ∈ s8_299Nodes[2]!.ys ∨ y ∈ s8_299Nodes[2]!.children.map Prod.fst := by
  change y < 299 at hy
  change 3 < r78_cross s8_299Tab s8_299Nodes[2]!.vs.toFinset y at hs
  rw [s8_299PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode2.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode2 hr s8_299PackedNode2Nodup
      (P:=3) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode2Guard ho hs

def s8_299PackedNode3 : ScalarNode := ⟨[1,8,121],[],[],[]⟩
theorem s8_299PackedNode3Eq : s8_299Nodes[3]! = s8_299PackedNode3 := rfl
theorem s8_299PackedNode3Nodup : s8_299PackedNode3.vs.Nodup := by decide +kernel
theorem s8_299PackedNode3RangeB : (s8_299PackedNode3.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode3Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[3]! s8_299Cuts[3]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode3 4 = true
  decide +kernel
theorem s8_299PackedNode3Links : r78_scalarLinks s8_299Nodes 3 = true := by decide +kernel
theorem s8_299PackedNode3Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode3 4 0 299 = true := by decide +kernel
theorem s8_299PackedNode3Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[3]!.vs.toFinset)
    (hs : s8_299Cuts[3]! < r78_cross s8_299Tab s8_299Nodes[3]!.vs.toFinset y) :
    y ∈ s8_299Nodes[3]!.ys ∨ y ∈ s8_299Nodes[3]!.children.map Prod.fst := by
  change y < 299 at hy
  change 4 < r78_cross s8_299Tab s8_299Nodes[3]!.vs.toFinset y at hs
  rw [s8_299PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode3.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode3 hr s8_299PackedNode3Nodup
      (P:=4) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
