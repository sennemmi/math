import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode0 : ScalarNode := ⟨[1,4,79],[71],[],[]⟩
theorem s8_209PackedNode0Eq : s8_209Nodes[0]! = s8_209PackedNode0 := rfl
theorem s8_209PackedNode0Nodup : s8_209PackedNode0.vs.Nodup := by decide +kernel
theorem s8_209PackedNode0RangeB : (s8_209PackedNode0.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode0Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[0]! s8_209Cuts[0]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode0 4 = true
  decide +kernel
theorem s8_209PackedNode0Links : r78_scalarLinks s8_209Nodes 0 = true := by decide +kernel
theorem s8_209PackedNode0Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode0 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode0Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[0]!.vs.toFinset)
    (hs : s8_209Cuts[0]! < r78_cross s8_209Tab s8_209Nodes[0]!.vs.toFinset y) :
    y ∈ s8_209Nodes[0]!.ys ∨ y ∈ s8_209Nodes[0]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[0]!.vs.toFinset y at hs
  rw [s8_209PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode0.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode0 hr s8_209PackedNode0Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode0Guard ho hs

def s8_209PackedNode1 : ScalarNode := ⟨[1,4,90],[3],[],[]⟩
theorem s8_209PackedNode1Eq : s8_209Nodes[1]! = s8_209PackedNode1 := rfl
theorem s8_209PackedNode1Nodup : s8_209PackedNode1.vs.Nodup := by decide +kernel
theorem s8_209PackedNode1RangeB : (s8_209PackedNode1.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode1Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[1]! s8_209Cuts[1]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode1 4 = true
  decide +kernel
theorem s8_209PackedNode1Links : r78_scalarLinks s8_209Nodes 1 = true := by decide +kernel
theorem s8_209PackedNode1Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode1 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode1Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[1]!.vs.toFinset)
    (hs : s8_209Cuts[1]! < r78_cross s8_209Tab s8_209Nodes[1]!.vs.toFinset y) :
    y ∈ s8_209Nodes[1]!.ys ∨ y ∈ s8_209Nodes[1]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[1]!.vs.toFinset y at hs
  rw [s8_209PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode1.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode1 hr s8_209PackedNode1Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode1Guard ho hs

def s8_209PackedNode2 : ScalarNode := ⟨[1,4,53,105,106,131],[3],[],[]⟩
theorem s8_209PackedNode2Eq : s8_209Nodes[2]! = s8_209PackedNode2 := rfl
theorem s8_209PackedNode2Nodup : s8_209PackedNode2.vs.Nodup := by decide +kernel
theorem s8_209PackedNode2RangeB : (s8_209PackedNode2.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode2Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[2]! s8_209Cuts[2]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode2 9 = true
  decide +kernel
theorem s8_209PackedNode2Links : r78_scalarLinks s8_209Nodes 2 = true := by decide +kernel
theorem s8_209PackedNode2Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode2 9 0 209 = true := by decide +kernel
theorem s8_209PackedNode2Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[2]!.vs.toFinset)
    (hs : s8_209Cuts[2]! < r78_cross s8_209Tab s8_209Nodes[2]!.vs.toFinset y) :
    y ∈ s8_209Nodes[2]!.ys ∨ y ∈ s8_209Nodes[2]!.children.map Prod.fst := by
  change y < 209 at hy
  change 9 < r78_cross s8_209Tab s8_209Nodes[2]!.vs.toFinset y at hs
  rw [s8_209PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode2.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode2 hr s8_209PackedNode2Nodup
      (P:=9) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode2Guard ho hs

def s8_209PackedNode3 : ScalarNode := ⟨[1,4,105,106,131],[3,2,157],[],[(53,2)]⟩
theorem s8_209PackedNode3Eq : s8_209Nodes[3]! = s8_209PackedNode3 := rfl
theorem s8_209PackedNode3Nodup : s8_209PackedNode3.vs.Nodup := by decide +kernel
theorem s8_209PackedNode3RangeB : (s8_209PackedNode3.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode3Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[3]! s8_209Cuts[3]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode3 5 = true
  decide +kernel
theorem s8_209PackedNode3Links : r78_scalarLinks s8_209Nodes 3 = true := by decide +kernel
theorem s8_209PackedNode3Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode3 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode3Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[3]!.vs.toFinset)
    (hs : s8_209Cuts[3]! < r78_cross s8_209Tab s8_209Nodes[3]!.vs.toFinset y) :
    y ∈ s8_209Nodes[3]!.ys ∨ y ∈ s8_209Nodes[3]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[3]!.vs.toFinset y at hs
  rw [s8_209PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode3.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode3 hr s8_209PackedNode3Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
