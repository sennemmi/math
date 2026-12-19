import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode4 : ScalarNode := ⟨[1,4,93,124,125],[3,2,62],[],[(186,3)]⟩
theorem s8_247PackedNode4Eq : s8_247Nodes[4]! = s8_247PackedNode4 := rfl
theorem s8_247PackedNode4Nodup : s8_247PackedNode4.vs.Nodup := by decide +kernel
theorem s8_247PackedNode4RangeB : (s8_247PackedNode4.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode4Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[4]! s8_247Cuts[4]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode4 6 = true
  decide +kernel
theorem s8_247PackedNode4Links : r78_scalarLinks s8_247Nodes 4 = true := by decide +kernel
theorem s8_247PackedNode4Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode4 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode4Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[4]!.vs.toFinset)
    (hs : s8_247Cuts[4]! < r78_cross s8_247Tab s8_247Nodes[4]!.vs.toFinset y) :
    y ∈ s8_247Nodes[4]!.ys ∨ y ∈ s8_247Nodes[4]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[4]!.vs.toFinset y at hs
  rw [s8_247PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode4.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode4 hr s8_247PackedNode4Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode4Guard ho hs

def s8_247PackedNode5 : ScalarNode := ⟨[1,4,93,125],[3,186,2],[],[(124,4)]⟩
theorem s8_247PackedNode5Eq : s8_247Nodes[5]! = s8_247PackedNode5 := rfl
theorem s8_247PackedNode5Nodup : s8_247PackedNode5.vs.Nodup := by decide +kernel
theorem s8_247PackedNode5RangeB : (s8_247PackedNode5.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode5Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[5]! s8_247Cuts[5]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode5 5 = true
  decide +kernel
theorem s8_247PackedNode5Links : r78_scalarLinks s8_247Nodes 5 = true := by decide +kernel
theorem s8_247PackedNode5Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode5 5 0 247 = true := by decide +kernel
theorem s8_247PackedNode5Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[5]!.vs.toFinset)
    (hs : s8_247Cuts[5]! < r78_cross s8_247Tab s8_247Nodes[5]!.vs.toFinset y) :
    y ∈ s8_247Nodes[5]!.ys ∨ y ∈ s8_247Nodes[5]!.children.map Prod.fst := by
  change y < 247 at hy
  change 5 < r78_cross s8_247Tab s8_247Nodes[5]!.vs.toFinset y at hs
  rw [s8_247PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode5.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode5 hr s8_247PackedNode5Nodup
      (P:=5) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode5Guard ho hs

def s8_247PackedNode6 : ScalarNode := ⟨[1,4,93,124],[],[],[(125,4)]⟩
theorem s8_247PackedNode6Eq : s8_247Nodes[6]! = s8_247PackedNode6 := rfl
theorem s8_247PackedNode6Nodup : s8_247PackedNode6.vs.Nodup := by decide +kernel
theorem s8_247PackedNode6RangeB : (s8_247PackedNode6.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode6Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[6]! s8_247Cuts[6]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode6 6 = true
  decide +kernel
theorem s8_247PackedNode6Links : r78_scalarLinks s8_247Nodes 6 = true := by decide +kernel
theorem s8_247PackedNode6Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode6 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode6Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[6]!.vs.toFinset)
    (hs : s8_247Cuts[6]! < r78_cross s8_247Tab s8_247Nodes[6]!.vs.toFinset y) :
    y ∈ s8_247Nodes[6]!.ys ∨ y ∈ s8_247Nodes[6]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[6]!.vs.toFinset y at hs
  rw [s8_247PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode6.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode6 hr s8_247PackedNode6Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode6Guard ho hs

def s8_247PackedNode7 : ScalarNode := ⟨[1,4,85,93],[8,170,2],[],[(166,1)]⟩
theorem s8_247PackedNode7Eq : s8_247Nodes[7]! = s8_247PackedNode7 := rfl
theorem s8_247PackedNode7Nodup : s8_247PackedNode7.vs.Nodup := by decide +kernel
theorem s8_247PackedNode7RangeB : (s8_247PackedNode7.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode7Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[7]! s8_247Cuts[7]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode7 5 = true
  decide +kernel
theorem s8_247PackedNode7Links : r78_scalarLinks s8_247Nodes 7 = true := by decide +kernel
theorem s8_247PackedNode7Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode7 5 0 247 = true := by decide +kernel
theorem s8_247PackedNode7Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[7]!.vs.toFinset)
    (hs : s8_247Cuts[7]! < r78_cross s8_247Tab s8_247Nodes[7]!.vs.toFinset y) :
    y ∈ s8_247Nodes[7]!.ys ∨ y ∈ s8_247Nodes[7]!.children.map Prod.fst := by
  change y < 247 at hy
  change 5 < r78_cross s8_247Tab s8_247Nodes[7]!.vs.toFinset y at hs
  rw [s8_247PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode7.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode7 hr s8_247PackedNode7Nodup
      (P:=5) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
