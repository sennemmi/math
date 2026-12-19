import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode4 : ScalarNode := ⟨[1,4,106,131],[3,53,2],[],[(105,3)]⟩
theorem s8_209PackedNode4Eq : s8_209Nodes[4]! = s8_209PackedNode4 := rfl
theorem s8_209PackedNode4Nodup : s8_209PackedNode4.vs.Nodup := by decide +kernel
theorem s8_209PackedNode4RangeB : (s8_209PackedNode4.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode4Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[4]! s8_209Cuts[4]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode4 5 = true
  decide +kernel
theorem s8_209PackedNode4Links : r78_scalarLinks s8_209Nodes 4 = true := by decide +kernel
theorem s8_209PackedNode4Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode4 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode4Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[4]!.vs.toFinset)
    (hs : s8_209Cuts[4]! < r78_cross s8_209Tab s8_209Nodes[4]!.vs.toFinset y) :
    y ∈ s8_209Nodes[4]!.ys ∨ y ∈ s8_209Nodes[4]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[4]!.vs.toFinset y at hs
  rw [s8_209PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode4.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode4 hr s8_209PackedNode4Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode4Guard ho hs

def s8_209PackedNode5 : ScalarNode := ⟨[1,4,105,131],[157,53,3,2],[],[(106,3)]⟩
theorem s8_209PackedNode5Eq : s8_209Nodes[5]! = s8_209PackedNode5 := rfl
theorem s8_209PackedNode5Nodup : s8_209PackedNode5.vs.Nodup := by decide +kernel
theorem s8_209PackedNode5RangeB : (s8_209PackedNode5.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode5Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[5]! s8_209Cuts[5]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode5 5 = true
  decide +kernel
theorem s8_209PackedNode5Links : r78_scalarLinks s8_209Nodes 5 = true := by decide +kernel
theorem s8_209PackedNode5Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode5 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode5Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[5]!.vs.toFinset)
    (hs : s8_209Cuts[5]! < r78_cross s8_209Tab s8_209Nodes[5]!.vs.toFinset y) :
    y ∈ s8_209Nodes[5]!.ys ∨ y ∈ s8_209Nodes[5]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[5]!.vs.toFinset y at hs
  rw [s8_209PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode5.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode5 hr s8_209PackedNode5Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode5Guard ho hs

def s8_209PackedNode6 : ScalarNode := ⟨[1,4,131],[3,157,71,53,2],[],[(106,4),(105,5)]⟩
theorem s8_209PackedNode6Eq : s8_209Nodes[6]! = s8_209PackedNode6 := rfl
theorem s8_209PackedNode6Nodup : s8_209PackedNode6.vs.Nodup := by decide +kernel
theorem s8_209PackedNode6RangeB : (s8_209PackedNode6.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode6Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[6]! s8_209Cuts[6]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode6 3 = true
  decide +kernel
theorem s8_209PackedNode6Links : r78_scalarLinks s8_209Nodes 6 = true := by decide +kernel
theorem s8_209PackedNode6Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode6 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode6Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[6]!.vs.toFinset)
    (hs : s8_209Cuts[6]! < r78_cross s8_209Tab s8_209Nodes[6]!.vs.toFinset y) :
    y ∈ s8_209Nodes[6]!.ys ∨ y ∈ s8_209Nodes[6]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[6]!.vs.toFinset y at hs
  rw [s8_209PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode6.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode6RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode6 hr s8_209PackedNode6Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode6Guard ho hs

def s8_209PackedNode7 : ScalarNode := ⟨[1,4,71,75,142,150],[8,2],[],[]⟩
theorem s8_209PackedNode7Eq : s8_209Nodes[7]! = s8_209PackedNode7 := rfl
theorem s8_209PackedNode7Nodup : s8_209PackedNode7.vs.Nodup := by decide +kernel
theorem s8_209PackedNode7RangeB : (s8_209PackedNode7.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode7Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[7]! s8_209Cuts[7]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode7 8 = true
  decide +kernel
theorem s8_209PackedNode7Links : r78_scalarLinks s8_209Nodes 7 = true := by decide +kernel
theorem s8_209PackedNode7Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode7 8 0 209 = true := by decide +kernel
theorem s8_209PackedNode7Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[7]!.vs.toFinset)
    (hs : s8_209Cuts[7]! < r78_cross s8_209Tab s8_209Nodes[7]!.vs.toFinset y) :
    y ∈ s8_209Nodes[7]!.ys ∨ y ∈ s8_209Nodes[7]!.children.map Prod.fst := by
  change y < 209 at hy
  change 8 < r78_cross s8_209Tab s8_209Nodes[7]!.vs.toFinset y at hs
  rw [s8_209PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode7.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode7RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode7 hr s8_209PackedNode7Nodup
      (P:=8) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
