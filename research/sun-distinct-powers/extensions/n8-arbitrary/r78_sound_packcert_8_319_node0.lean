import r78_sound_packcert_8_319_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_319PackedNode0 : ScalarNode := ⟨[1,5,40],[160,80,20,10],[],[]⟩
theorem s8_319PackedNode0Eq : s8_319Nodes[0]! = s8_319PackedNode0 := rfl
theorem s8_319PackedNode0Nodup : s8_319PackedNode0.vs.Nodup := by decide +kernel
theorem s8_319PackedNode0RangeB : (s8_319PackedNode0.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode0Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[0]! s8_319Cuts[0]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode0 3 = true
  decide +kernel
theorem s8_319PackedNode0Links : r78_scalarLinks s8_319Nodes 0 = true := by decide +kernel
theorem s8_319PackedNode0Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode0 3 0 319 = true := by decide +kernel
theorem s8_319PackedNode0Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[0]!.vs.toFinset)
    (hs : s8_319Cuts[0]! < r78_cross s8_319Tab s8_319Nodes[0]!.vs.toFinset y) :
    y ∈ s8_319Nodes[0]!.ys ∨ y ∈ s8_319Nodes[0]!.children.map Prod.fst := by
  change y < 319 at hy
  change 3 < r78_cross s8_319Tab s8_319Nodes[0]!.vs.toFinset y at hs
  rw [s8_319PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode0.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode0 hr s8_319PackedNode0Nodup
      (P:=3) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode0Guard ho hs

def s8_319PackedNode1 : ScalarNode := ⟨[1,7,46],[274,241,163,92,3],[],[]⟩
theorem s8_319PackedNode1Eq : s8_319Nodes[1]! = s8_319PackedNode1 := rfl
theorem s8_319PackedNode1Nodup : s8_319PackedNode1.vs.Nodup := by decide +kernel
theorem s8_319PackedNode1RangeB : (s8_319PackedNode1.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode1Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[1]! s8_319Cuts[1]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode1 3 = true
  decide +kernel
theorem s8_319PackedNode1Links : r78_scalarLinks s8_319Nodes 1 = true := by decide +kernel
theorem s8_319PackedNode1Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode1 3 0 319 = true := by decide +kernel
theorem s8_319PackedNode1Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[1]!.vs.toFinset)
    (hs : s8_319Cuts[1]! < r78_cross s8_319Tab s8_319Nodes[1]!.vs.toFinset y) :
    y ∈ s8_319Nodes[1]!.ys ∨ y ∈ s8_319Nodes[1]!.children.map Prod.fst := by
  change y < 319 at hy
  change 3 < r78_cross s8_319Tab s8_319Nodes[1]!.vs.toFinset y at hs
  rw [s8_319PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode1.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode1 hr s8_319PackedNode1Nodup
      (P:=3) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode1Guard ho hs

def s8_319PackedNode2 : ScalarNode := ⟨[1,7,92],[],[],[]⟩
theorem s8_319PackedNode2Eq : s8_319Nodes[2]! = s8_319PackedNode2 := rfl
theorem s8_319PackedNode2Nodup : s8_319PackedNode2.vs.Nodup := by decide +kernel
theorem s8_319PackedNode2RangeB : (s8_319PackedNode2.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode2Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[2]! s8_319Cuts[2]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode2 4 = true
  decide +kernel
theorem s8_319PackedNode2Links : r78_scalarLinks s8_319Nodes 2 = true := by decide +kernel
theorem s8_319PackedNode2Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode2 4 0 319 = true := by decide +kernel
theorem s8_319PackedNode2Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[2]!.vs.toFinset)
    (hs : s8_319Cuts[2]! < r78_cross s8_319Tab s8_319Nodes[2]!.vs.toFinset y) :
    y ∈ s8_319Nodes[2]!.ys ∨ y ∈ s8_319Nodes[2]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s8_319Tab s8_319Nodes[2]!.vs.toFinset y at hs
  rw [s8_319PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode2.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode2 hr s8_319PackedNode2Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode2Guard ho hs

def s8_319PackedNode3 : ScalarNode := ⟨[1,7,229],[274,215,92,4,2],[],[]⟩
theorem s8_319PackedNode3Eq : s8_319Nodes[3]! = s8_319PackedNode3 := rfl
theorem s8_319PackedNode3Nodup : s8_319PackedNode3.vs.Nodup := by decide +kernel
theorem s8_319PackedNode3RangeB : (s8_319PackedNode3.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s8_319PackedNode3Bound : r78_exceptBoundOK s8_319Tab s8_319Nodes[3]! s8_319Cuts[3]! = true := by
  change r78_exceptBoundOK s8_319Tab s8_319PackedNode3 3 = true
  decide +kernel
theorem s8_319PackedNode3Links : r78_scalarLinks s8_319Nodes 3 = true := by decide +kernel
theorem s8_319PackedNode3Guard : r78_packExcept 319 s8_319Packed s8_319PackedNode3 3 0 319 = true := by decide +kernel
theorem s8_319PackedNode3Cov (y : Nat) (hy : y < s8_319Tab.d) (ho : y ∉ s8_319Nodes[3]!.vs.toFinset)
    (hs : s8_319Cuts[3]! < r78_cross s8_319Tab s8_319Nodes[3]!.vs.toFinset y) :
    y ∈ s8_319Nodes[3]!.ys ∨ y ∈ s8_319Nodes[3]!.children.map Prod.fst := by
  change y < 319 at hy
  change 3 < r78_cross s8_319Tab s8_319Nodes[3]!.vs.toFinset y at hs
  rw [s8_319PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_319PackedNode3.vs, a < s8_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_319PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_319Tab s8_319Packed s8_319PackedSpec s8_319PackedNode3 hr s8_319PackedNode3Nodup
      (P:=3) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_319PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
