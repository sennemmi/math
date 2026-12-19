import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode0 : ScalarNode := ⟨[1,3,24,141],[95,94,6],[],[]⟩
theorem s8_187PackedNode0Eq : s8_187Nodes[0]! = s8_187PackedNode0 := rfl
theorem s8_187PackedNode0Nodup : s8_187PackedNode0.vs.Nodup := by decide +kernel
theorem s8_187PackedNode0RangeB : (s8_187PackedNode0.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode0Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[0]! s8_187Cuts[0]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode0 5 = true
  decide +kernel
theorem s8_187PackedNode0Links : r78_scalarLinks s8_187Nodes 0 = true := by decide +kernel
theorem s8_187PackedNode0Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode0 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode0Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[0]!.vs.toFinset)
    (hs : s8_187Cuts[0]! < r78_cross s8_187Tab s8_187Nodes[0]!.vs.toFinset y) :
    y ∈ s8_187Nodes[0]!.ys ∨ y ∈ s8_187Nodes[0]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[0]!.vs.toFinset y at hs
  rw [s8_187PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode0.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode0 hr s8_187PackedNode0Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode0Guard ho hs

def s8_187PackedNode1 : ScalarNode := ⟨[1,3,4,6,12,24],[8,2],[],[]⟩
theorem s8_187PackedNode1Eq : s8_187Nodes[1]! = s8_187PackedNode1 := rfl
theorem s8_187PackedNode1Nodup : s8_187PackedNode1.vs.Nodup := by decide +kernel
theorem s8_187PackedNode1RangeB : (s8_187PackedNode1.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode1Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[1]! s8_187Cuts[1]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode1 8 = true
  decide +kernel
theorem s8_187PackedNode1Links : r78_scalarLinks s8_187Nodes 1 = true := by decide +kernel
theorem s8_187PackedNode1Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode1 8 0 187 = true := by decide +kernel
theorem s8_187PackedNode1Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[1]!.vs.toFinset)
    (hs : s8_187Cuts[1]! < r78_cross s8_187Tab s8_187Nodes[1]!.vs.toFinset y) :
    y ∈ s8_187Nodes[1]!.ys ∨ y ∈ s8_187Nodes[1]!.children.map Prod.fst := by
  change y < 187 at hy
  change 8 < r78_cross s8_187Tab s8_187Nodes[1]!.vs.toFinset y at hs
  rw [s8_187PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode1.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode1 hr s8_187PackedNode1Nodup
      (P:=8) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode1Guard ho hs

def s8_187PackedNode2 : ScalarNode := ⟨[1,3,4,6,24],[8,2,95],[],[(12,1)]⟩
theorem s8_187PackedNode2Eq : s8_187Nodes[2]! = s8_187PackedNode2 := rfl
theorem s8_187PackedNode2Nodup : s8_187PackedNode2.vs.Nodup := by decide +kernel
theorem s8_187PackedNode2RangeB : (s8_187PackedNode2.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode2Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[2]! s8_187Cuts[2]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode2 6 = true
  decide +kernel
theorem s8_187PackedNode2Links : r78_scalarLinks s8_187Nodes 2 = true := by decide +kernel
theorem s8_187PackedNode2Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode2 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode2Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[2]!.vs.toFinset)
    (hs : s8_187Cuts[2]! < r78_cross s8_187Tab s8_187Nodes[2]!.vs.toFinset y) :
    y ∈ s8_187Nodes[2]!.ys ∨ y ∈ s8_187Nodes[2]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[2]!.vs.toFinset y at hs
  rw [s8_187PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode2.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode2 hr s8_187PackedNode2Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode2Guard ho hs

def s8_187PackedNode3 : ScalarNode := ⟨[1,3,6,24],[],[],[(4,2)]⟩
theorem s8_187PackedNode3Eq : s8_187Nodes[3]! = s8_187PackedNode3 := rfl
theorem s8_187PackedNode3Nodup : s8_187PackedNode3.vs.Nodup := by decide +kernel
theorem s8_187PackedNode3RangeB : (s8_187PackedNode3.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode3Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[3]! s8_187Cuts[3]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode3 6 = true
  decide +kernel
theorem s8_187PackedNode3Links : r78_scalarLinks s8_187Nodes 3 = true := by decide +kernel
theorem s8_187PackedNode3Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode3 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode3Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[3]!.vs.toFinset)
    (hs : s8_187Cuts[3]! < r78_cross s8_187Tab s8_187Nodes[3]!.vs.toFinset y) :
    y ∈ s8_187Nodes[3]!.ys ∨ y ∈ s8_187Nodes[3]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[3]!.vs.toFinset y at hs
  rw [s8_187PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode3.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode3 hr s8_187PackedNode3Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
