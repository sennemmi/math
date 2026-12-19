import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode0 : ScalarNode := ⟨[1,4,28,56,111,112],[3],[],[]⟩
theorem s8_221PackedNode0Eq : s8_221Nodes[0]! = s8_221PackedNode0 := rfl
theorem s8_221PackedNode0Nodup : s8_221PackedNode0.vs.Nodup := by decide +kernel
theorem s8_221PackedNode0RangeB : (s8_221PackedNode0.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode0Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[0]! s8_221Cuts[0]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode0 9 = true
  decide +kernel
theorem s8_221PackedNode0Links : r78_scalarLinks s8_221Nodes 0 = true := by decide +kernel
theorem s8_221PackedNode0Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode0 9 0 221 = true := by decide +kernel
theorem s8_221PackedNode0Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[0]!.vs.toFinset)
    (hs : s8_221Cuts[0]! < r78_cross s8_221Tab s8_221Nodes[0]!.vs.toFinset y) :
    y ∈ s8_221Nodes[0]!.ys ∨ y ∈ s8_221Nodes[0]!.children.map Prod.fst := by
  change y < 221 at hy
  change 9 < r78_cross s8_221Tab s8_221Nodes[0]!.vs.toFinset y at hs
  rw [s8_221PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode0.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode0 hr s8_221PackedNode0Nodup
      (P:=9) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode0Guard ho hs

def s8_221PackedNode1 : ScalarNode := ⟨[1,4,28,111,112],[3,2,166],[],[(56,0)]⟩
theorem s8_221PackedNode1Eq : s8_221Nodes[1]! = s8_221PackedNode1 := rfl
theorem s8_221PackedNode1Nodup : s8_221PackedNode1.vs.Nodup := by decide +kernel
theorem s8_221PackedNode1RangeB : (s8_221PackedNode1.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode1Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[1]! s8_221Cuts[1]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode1 6 = true
  decide +kernel
theorem s8_221PackedNode1Links : r78_scalarLinks s8_221Nodes 1 = true := by decide +kernel
theorem s8_221PackedNode1Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode1 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode1Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[1]!.vs.toFinset)
    (hs : s8_221Cuts[1]! < r78_cross s8_221Tab s8_221Nodes[1]!.vs.toFinset y) :
    y ∈ s8_221Nodes[1]!.ys ∨ y ∈ s8_221Nodes[1]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[1]!.vs.toFinset y at hs
  rw [s8_221PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode1.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode1 hr s8_221PackedNode1Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode1Guard ho hs

def s8_221PackedNode2 : ScalarNode := ⟨[1,4,28,112],[3,56,2],[],[(111,1)]⟩
theorem s8_221PackedNode2Eq : s8_221Nodes[2]! = s8_221PackedNode2 := rfl
theorem s8_221PackedNode2Nodup : s8_221PackedNode2.vs.Nodup := by decide +kernel
theorem s8_221PackedNode2RangeB : (s8_221PackedNode2.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode2Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[2]! s8_221Cuts[2]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode2 5 = true
  decide +kernel
theorem s8_221PackedNode2Links : r78_scalarLinks s8_221Nodes 2 = true := by decide +kernel
theorem s8_221PackedNode2Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode2 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode2Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[2]!.vs.toFinset)
    (hs : s8_221Cuts[2]! < r78_cross s8_221Tab s8_221Nodes[2]!.vs.toFinset y) :
    y ∈ s8_221Nodes[2]!.ys ∨ y ∈ s8_221Nodes[2]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[2]!.vs.toFinset y at hs
  rw [s8_221PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode2.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode2 hr s8_221PackedNode2Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode2Guard ho hs

def s8_221PackedNode3 : ScalarNode := ⟨[1,4,28,111],[],[],[(112,1)]⟩
theorem s8_221PackedNode3Eq : s8_221Nodes[3]! = s8_221PackedNode3 := rfl
theorem s8_221PackedNode3Nodup : s8_221PackedNode3.vs.Nodup := by decide +kernel
theorem s8_221PackedNode3RangeB : (s8_221PackedNode3.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode3Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[3]! s8_221Cuts[3]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode3 6 = true
  decide +kernel
theorem s8_221PackedNode3Links : r78_scalarLinks s8_221Nodes 3 = true := by decide +kernel
theorem s8_221PackedNode3Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode3 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode3Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[3]!.vs.toFinset)
    (hs : s8_221Cuts[3]! < r78_cross s8_221Tab s8_221Nodes[3]!.vs.toFinset y) :
    y ∈ s8_221Nodes[3]!.ys ∨ y ∈ s8_221Nodes[3]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[3]!.vs.toFinset y at hs
  rw [s8_221PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode3.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode3 hr s8_221PackedNode3Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
