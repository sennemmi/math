import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode0 : ScalarNode := ⟨[1,3,18,72,73,108],[54],[],[]⟩
theorem s8_143PackedNode0Eq : s8_143Nodes[0]! = s8_143PackedNode0 := rfl
theorem s8_143PackedNode0Nodup : s8_143PackedNode0.vs.Nodup := by decide +kernel
theorem s8_143PackedNode0RangeB : (s8_143PackedNode0.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode0Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[0]! s8_143Cuts[0]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode0 9 = true
  decide +kernel
theorem s8_143PackedNode0Links : r78_scalarLinks s8_143Nodes 0 = true := by decide +kernel
theorem s8_143PackedNode0Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode0 9 0 143 = true := by decide +kernel
theorem s8_143PackedNode0Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[0]!.vs.toFinset)
    (hs : s8_143Cuts[0]! < r78_cross s8_143Tab s8_143Nodes[0]!.vs.toFinset y) :
    y ∈ s8_143Nodes[0]!.ys ∨ y ∈ s8_143Nodes[0]!.children.map Prod.fst := by
  change y < 143 at hy
  change 9 < r78_cross s8_143Tab s8_143Nodes[0]!.vs.toFinset y at hs
  rw [s8_143PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode0.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode0 hr s8_143PackedNode0Nodup
      (P:=9) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode0Guard ho hs

def s8_143PackedNode1 : ScalarNode := ⟨[1,3,18,72,108],[54,36,2],[],[(73,0)]⟩
theorem s8_143PackedNode1Eq : s8_143Nodes[1]! = s8_143PackedNode1 := rfl
theorem s8_143PackedNode1Nodup : s8_143PackedNode1.vs.Nodup := by decide +kernel
theorem s8_143PackedNode1RangeB : (s8_143PackedNode1.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode1Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[1]! s8_143Cuts[1]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode1 6 = true
  decide +kernel
theorem s8_143PackedNode1Links : r78_scalarLinks s8_143Nodes 1 = true := by decide +kernel
theorem s8_143PackedNode1Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode1 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode1Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[1]!.vs.toFinset)
    (hs : s8_143Cuts[1]! < r78_cross s8_143Tab s8_143Nodes[1]!.vs.toFinset y) :
    y ∈ s8_143Nodes[1]!.ys ∨ y ∈ s8_143Nodes[1]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[1]!.vs.toFinset y at hs
  rw [s8_143PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode1.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode1 hr s8_143PackedNode1Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode1Guard ho hs

def s8_143PackedNode2 : ScalarNode := ⟨[1,3,18,108],[73,54,36,6],[],[(72,1)]⟩
theorem s8_143PackedNode2Eq : s8_143Nodes[2]! = s8_143PackedNode2 := rfl
theorem s8_143PackedNode2Nodup : s8_143PackedNode2.vs.Nodup := by decide +kernel
theorem s8_143PackedNode2RangeB : (s8_143PackedNode2.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode2Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[2]! s8_143Cuts[2]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode2 5 = true
  decide +kernel
theorem s8_143PackedNode2Links : r78_scalarLinks s8_143Nodes 2 = true := by decide +kernel
theorem s8_143PackedNode2Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode2 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode2Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[2]!.vs.toFinset)
    (hs : s8_143Cuts[2]! < r78_cross s8_143Tab s8_143Nodes[2]!.vs.toFinset y) :
    y ∈ s8_143Nodes[2]!.ys ∨ y ∈ s8_143Nodes[2]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[2]!.vs.toFinset y at hs
  rw [s8_143PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode2.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode2 hr s8_143PackedNode2Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode2Guard ho hs

def s8_143PackedNode3 : ScalarNode := ⟨[1,3,18,72],[],[],[(108,1)]⟩
theorem s8_143PackedNode3Eq : s8_143Nodes[3]! = s8_143PackedNode3 := rfl
theorem s8_143PackedNode3Nodup : s8_143PackedNode3.vs.Nodup := by decide +kernel
theorem s8_143PackedNode3RangeB : (s8_143PackedNode3.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode3Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[3]! s8_143Cuts[3]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode3 6 = true
  decide +kernel
theorem s8_143PackedNode3Links : r78_scalarLinks s8_143Nodes 3 = true := by decide +kernel
theorem s8_143PackedNode3Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode3 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode3Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[3]!.vs.toFinset)
    (hs : s8_143Cuts[3]! < r78_cross s8_143Tab s8_143Nodes[3]!.vs.toFinset y) :
    y ∈ s8_143Nodes[3]!.ys ∨ y ∈ s8_143Nodes[3]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[3]!.vs.toFinset y at hs
  rw [s8_143PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode3.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode3 hr s8_143PackedNode3Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
