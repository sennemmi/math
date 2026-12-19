import r78_sound_packcert_7_341_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_341PackedNode0 : ScalarNode := ⟨[1,7,49],[195,2],[],[]⟩
theorem s7_341PackedNode0Eq : s7_341Nodes[0]! = s7_341PackedNode0 := rfl
theorem s7_341PackedNode0Nodup : s7_341PackedNode0.vs.Nodup := by decide +kernel
theorem s7_341PackedNode0RangeB : (s7_341PackedNode0.vs.all (fun a => decide (a < 341))) = true := by decide +kernel
theorem s7_341PackedNode0Bound : r78_exceptBoundOK s7_341Tab s7_341Nodes[0]! s7_341Cuts[0]! = true := by
  change r78_exceptBoundOK s7_341Tab s7_341PackedNode0 3 = true
  decide +kernel
theorem s7_341PackedNode0Links : r78_scalarLinks s7_341Nodes 0 = true := by decide +kernel
theorem s7_341PackedNode0Guard : r78_packExcept 341 s7_341Packed s7_341PackedNode0 3 0 341 = true := by decide +kernel
theorem s7_341PackedNode0Cov (y : Nat) (hy : y < s7_341Tab.d) (ho : y ∉ s7_341Nodes[0]!.vs.toFinset)
    (hs : s7_341Cuts[0]! < r78_cross s7_341Tab s7_341Nodes[0]!.vs.toFinset y) :
    y ∈ s7_341Nodes[0]!.ys ∨ y ∈ s7_341Nodes[0]!.children.map Prod.fst := by
  change y < 341 at hy
  change 3 < r78_cross s7_341Tab s7_341Nodes[0]!.vs.toFinset y at hs
  rw [s7_341PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_341PackedNode0.vs, a < s7_341Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_341PackedNode0RangeB a ha)
  apply r78_packExcept_spec s7_341Tab s7_341Packed s7_341PackedSpec s7_341PackedNode0 hr s7_341PackedNode0Nodup
      (P:=3) (lo:=0) (len:=341) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_341PackedNode0Guard ho hs

end SunDistinctPowers.EightLocal.R78
