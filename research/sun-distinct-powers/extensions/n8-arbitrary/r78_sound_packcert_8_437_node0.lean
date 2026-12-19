import r78_sound_packcert_8_437_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_437PackedNode0 : ScalarNode := ⟨[1,55,89],[328,220,219,110],[],[]⟩
theorem s8_437PackedNode0Eq : s8_437Nodes[0]! = s8_437PackedNode0 := rfl
theorem s8_437PackedNode0Nodup : s8_437PackedNode0.vs.Nodup := by decide +kernel
theorem s8_437PackedNode0RangeB : (s8_437PackedNode0.vs.all (fun a => decide (a < 437))) = true := by decide +kernel
theorem s8_437PackedNode0Bound : r78_exceptBoundOK s8_437Tab s8_437Nodes[0]! s8_437Cuts[0]! = true := by
  change r78_exceptBoundOK s8_437Tab s8_437PackedNode0 3 = true
  decide +kernel
theorem s8_437PackedNode0Links : r78_scalarLinks s8_437Nodes 0 = true := by decide +kernel
theorem s8_437PackedNode0Guard : r78_packExcept 437 s8_437Packed s8_437PackedNode0 3 0 437 = true := by decide +kernel
theorem s8_437PackedNode0Cov (y : Nat) (hy : y < s8_437Tab.d) (ho : y ∉ s8_437Nodes[0]!.vs.toFinset)
    (hs : s8_437Cuts[0]! < r78_cross s8_437Tab s8_437Nodes[0]!.vs.toFinset y) :
    y ∈ s8_437Nodes[0]!.ys ∨ y ∈ s8_437Nodes[0]!.children.map Prod.fst := by
  change y < 437 at hy
  change 3 < r78_cross s8_437Tab s8_437Nodes[0]!.vs.toFinset y at hs
  rw [s8_437PackedNode0Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_437PackedNode0.vs, a < s8_437Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_437PackedNode0RangeB a ha)
  apply r78_packExcept_spec s8_437Tab s8_437Packed s8_437PackedSpec s8_437PackedNode0 hr s8_437PackedNode0Nodup
      (P:=3) (lo:=0) (len:=437) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_437PackedNode0Guard ho hs

end SunDistinctPowers.EightLocal.R78
