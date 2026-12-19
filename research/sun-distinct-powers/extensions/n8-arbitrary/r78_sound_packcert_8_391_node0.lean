import r78_sound_packcert_8_391_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_391PackedNode0 : ScalarNode := ⟨[1,7,49],[196,98],[],[]⟩
theorem s8_391PackedNode0Eq : s8_391Nodes[0]! = s8_391PackedNode0 := rfl
theorem s8_391PackedNode0Nodup : s8_391PackedNode0.vs.Nodup := by decide +kernel
theorem s8_391PackedNode0RangeB : (s8_391PackedNode0.vs.all (fun a => decide (a < 391))) = true := by decide +kernel
theorem s8_391PackedNode0Bound : r78_exceptBoundOK s8_391Tab s8_391Nodes[0]! s8_391Cuts[0]! = true := by
  change r78_exceptBoundOK s8_391Tab s8_391PackedNode0 3 = true
  decide +kernel
theorem s8_391PackedNode0Links : r78_scalarLinks s8_391Nodes 0 = true := by decide +kernel
theorem s8_391PackedNode0Guard : r78_packExcept 391 s8_391Packed s8_391PackedNode0 3 0 391 = true := by decide +kernel
theorem s8_391PackedNode0Cov (y : Nat) (hy : y < s8_391Tab.d) (ho : y ∉ s8_391Nodes[0]!.vs.toFinset)
    (hs : s8_391Cuts[0]! < r78_cross s8_391Tab s8_391Nodes[0]!.vs.toFinset y) :
    y ∈ s8_391Nodes[0]!.ys ∨ y ∈ s8_391Nodes[0]!.children.map Prod.fst := by
  change y < 391 at hy
  change 3 < r78_cross s8_391Tab s8_391Nodes[0]!.vs.toFinset y at hs
  rw [s8_391PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_391PackedNode0.vs, a < s8_391Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_391PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_391Tab s8_391Packed s8_391PackedSpec s8_391PackedNode0 hr s8_391PackedNode0Nodup
      (P:=3) (lo:=0) (len:=391) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_391PackedNode0Guard ho hs

end SunDistinctPowers.EightLocal.R78
