import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode6 : ScalarNode := ⟨[1,36,60],[],[],[]⟩
theorem s7_209PackedNode6Eq : s7_209Nodes[6]! = s7_209PackedNode6 := rfl
theorem s7_209PackedNode6Nodup : s7_209PackedNode6.vs.Nodup := by decide +kernel
theorem s7_209PackedNode6RangeB : (s7_209PackedNode6.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode6Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[6]! s7_209Cuts[6]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode6 4 = true
  decide +kernel
theorem s7_209PackedNode6Links : r78_scalarLinks s7_209Nodes 6 = true := by decide +kernel
theorem s7_209PackedNode6Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode6 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode6Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[6]!.vs.toFinset)
    (hs : s7_209Cuts[6]! < r78_cross s7_209Tab s7_209Nodes[6]!.vs.toFinset y) :
    y ∈ s7_209Nodes[6]!.ys ∨ y ∈ s7_209Nodes[6]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[6]!.vs.toFinset y at hs
  rw [s7_209PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode6.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode6RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode6 hr s7_209PackedNode6Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode6Guard ho hs

def s7_209PackedNode7 : ScalarNode := ⟨[1,36,84],[],[],[]⟩
theorem s7_209PackedNode7Eq : s7_209Nodes[7]! = s7_209PackedNode7 := rfl
theorem s7_209PackedNode7Nodup : s7_209PackedNode7.vs.Nodup := by decide +kernel
theorem s7_209PackedNode7RangeB : (s7_209PackedNode7.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode7Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[7]! s7_209Cuts[7]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode7 4 = true
  decide +kernel
theorem s7_209PackedNode7Links : r78_scalarLinks s7_209Nodes 7 = true := by decide +kernel
theorem s7_209PackedNode7Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode7 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode7Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[7]!.vs.toFinset)
    (hs : s7_209Cuts[7]! < r78_cross s7_209Tab s7_209Nodes[7]!.vs.toFinset y) :
    y ∈ s7_209Nodes[7]!.ys ∨ y ∈ s7_209Nodes[7]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[7]!.vs.toFinset y at hs
  rw [s7_209PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode7.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode7RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode7 hr s7_209PackedNode7Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
