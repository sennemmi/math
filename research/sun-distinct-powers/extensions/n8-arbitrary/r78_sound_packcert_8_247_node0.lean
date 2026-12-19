import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode0 : ScalarNode := ⟨[1,4,85,93,166,170],[8,2],[],[]⟩
theorem s8_247PackedNode0Eq : s8_247Nodes[0]! = s8_247PackedNode0 := rfl
theorem s8_247PackedNode0Nodup : s8_247PackedNode0.vs.Nodup := by decide +kernel
theorem s8_247PackedNode0RangeB : (s8_247PackedNode0.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode0Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[0]! s8_247Cuts[0]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode0 8 = true
  decide +kernel
theorem s8_247PackedNode0Links : r78_scalarLinks s8_247Nodes 0 = true := by decide +kernel
theorem s8_247PackedNode0Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode0 8 0 247 = true := by decide +kernel
theorem s8_247PackedNode0Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[0]!.vs.toFinset)
    (hs : s8_247Cuts[0]! < r78_cross s8_247Tab s8_247Nodes[0]!.vs.toFinset y) :
    y ∈ s8_247Nodes[0]!.ys ∨ y ∈ s8_247Nodes[0]!.children.map Prod.fst := by
  change y < 247 at hy
  change 8 < r78_cross s8_247Tab s8_247Nodes[0]!.vs.toFinset y at hs
  rw [s8_247PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode0.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode0 hr s8_247PackedNode0Nodup
      (P:=8) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode0Guard ho hs

def s8_247PackedNode1 : ScalarNode := ⟨[1,4,85,93,166],[8,2,83],[],[(170,0)]⟩
theorem s8_247PackedNode1Eq : s8_247Nodes[1]! = s8_247PackedNode1 := rfl
theorem s8_247PackedNode1Nodup : s8_247PackedNode1.vs.Nodup := by decide +kernel
theorem s8_247PackedNode1RangeB : (s8_247PackedNode1.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode1Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[1]! s8_247Cuts[1]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode1 6 = true
  decide +kernel
theorem s8_247PackedNode1Links : r78_scalarLinks s8_247Nodes 1 = true := by decide +kernel
theorem s8_247PackedNode1Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode1 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode1Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[1]!.vs.toFinset)
    (hs : s8_247Cuts[1]! < r78_cross s8_247Tab s8_247Nodes[1]!.vs.toFinset y) :
    y ∈ s8_247Nodes[1]!.ys ∨ y ∈ s8_247Nodes[1]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[1]!.vs.toFinset y at hs
  rw [s8_247PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode1.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode1RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode1 hr s8_247PackedNode1Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode1Guard ho hs

def s8_247PackedNode2 : ScalarNode := ⟨[1,4,93,166],[170,124,8,2],[],[(85,1)]⟩
theorem s8_247PackedNode2Eq : s8_247Nodes[2]! = s8_247PackedNode2 := rfl
theorem s8_247PackedNode2Nodup : s8_247PackedNode2.vs.Nodup := by decide +kernel
theorem s8_247PackedNode2RangeB : (s8_247PackedNode2.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode2Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[2]! s8_247Cuts[2]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode2 5 = true
  decide +kernel
theorem s8_247PackedNode2Links : r78_scalarLinks s8_247Nodes 2 = true := by decide +kernel
theorem s8_247PackedNode2Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode2 5 0 247 = true := by decide +kernel
theorem s8_247PackedNode2Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[2]!.vs.toFinset)
    (hs : s8_247Cuts[2]! < r78_cross s8_247Tab s8_247Nodes[2]!.vs.toFinset y) :
    y ∈ s8_247Nodes[2]!.ys ∨ y ∈ s8_247Nodes[2]!.children.map Prod.fst := by
  change y < 247 at hy
  change 5 < r78_cross s8_247Tab s8_247Nodes[2]!.vs.toFinset y at hs
  rw [s8_247PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode2.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode2RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode2 hr s8_247PackedNode2Nodup
      (P:=5) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode2Guard ho hs

def s8_247PackedNode3 : ScalarNode := ⟨[1,4,93,124,125,186],[3],[],[]⟩
theorem s8_247PackedNode3Eq : s8_247Nodes[3]! = s8_247PackedNode3 := rfl
theorem s8_247PackedNode3Nodup : s8_247PackedNode3.vs.Nodup := by decide +kernel
theorem s8_247PackedNode3RangeB : (s8_247PackedNode3.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode3Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[3]! s8_247Cuts[3]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode3 9 = true
  decide +kernel
theorem s8_247PackedNode3Links : r78_scalarLinks s8_247Nodes 3 = true := by decide +kernel
theorem s8_247PackedNode3Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode3 9 0 247 = true := by decide +kernel
theorem s8_247PackedNode3Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[3]!.vs.toFinset)
    (hs : s8_247Cuts[3]! < r78_cross s8_247Tab s8_247Nodes[3]!.vs.toFinset y) :
    y ∈ s8_247Nodes[3]!.ys ∨ y ∈ s8_247Nodes[3]!.children.map Prod.fst := by
  change y < 247 at hy
  change 9 < r78_cross s8_247Tab s8_247Nodes[3]!.vs.toFinset y at hs
  rw [s8_247PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode3.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode3RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode3 hr s8_247PackedNode3Nodup
      (P:=9) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
