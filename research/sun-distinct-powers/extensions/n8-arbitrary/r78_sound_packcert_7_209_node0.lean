import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode0 : ScalarNode := ⟨[1,5,30],[15,10],[],[]⟩
theorem s7_209PackedNode0Eq : s7_209Nodes[0]! = s7_209PackedNode0 := rfl
theorem s7_209PackedNode0Nodup : s7_209PackedNode0.vs.Nodup := by decide +kernel
theorem s7_209PackedNode0RangeB : (s7_209PackedNode0.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode0Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[0]! s7_209Cuts[0]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode0 3 = true
  decide +kernel
theorem s7_209PackedNode0Links : r78_scalarLinks s7_209Nodes 0 = true := by decide +kernel
theorem s7_209PackedNode0Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode0 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode0Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[0]!.vs.toFinset)
    (hs : s7_209Cuts[0]! < r78_cross s7_209Tab s7_209Nodes[0]!.vs.toFinset y) :
    y ∈ s7_209Nodes[0]!.ys ∨ y ∈ s7_209Nodes[0]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[0]!.vs.toFinset y at hs
  rw [s7_209PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode0.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode0 hr s7_209PackedNode0Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode0Guard ho hs

def s7_209PackedNode1 : ScalarNode := ⟨[1,5,35],[105,70],[],[]⟩
theorem s7_209PackedNode1Eq : s7_209Nodes[1]! = s7_209PackedNode1 := rfl
theorem s7_209PackedNode1Nodup : s7_209PackedNode1.vs.Nodup := by decide +kernel
theorem s7_209PackedNode1RangeB : (s7_209PackedNode1.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode1Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[1]! s7_209Cuts[1]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode1 3 = true
  decide +kernel
theorem s7_209PackedNode1Links : r78_scalarLinks s7_209Nodes 1 = true := by decide +kernel
theorem s7_209PackedNode1Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode1 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode1Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[1]!.vs.toFinset)
    (hs : s7_209Cuts[1]! < r78_cross s7_209Tab s7_209Nodes[1]!.vs.toFinset y) :
    y ∈ s7_209Nodes[1]!.ys ∨ y ∈ s7_209Nodes[1]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[1]!.vs.toFinset y at hs
  rw [s7_209PackedNode1Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode1.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode1RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode1 hr s7_209PackedNode1Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode1Guard ho hs

end SunDistinctPowers.EightLocal.R78
