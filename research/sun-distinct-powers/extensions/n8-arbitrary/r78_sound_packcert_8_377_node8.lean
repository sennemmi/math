import r78_sound_packcert_8_377_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_377PackedNode8 : ScalarNode := ⟨[1,8,270],[254,4,2],[],[]⟩
theorem s8_377PackedNode8Eq : s8_377Nodes[8]! = s8_377PackedNode8 := rfl
theorem s8_377PackedNode8Nodup : s8_377PackedNode8.vs.Nodup := by decide +kernel
theorem s8_377PackedNode8RangeB : (s8_377PackedNode8.vs.all (fun a => decide (a < 377))) = true := by decide +kernel
theorem s8_377PackedNode8Bound : r78_exceptBoundOK s8_377Tab s8_377Nodes[8]! s8_377Cuts[8]! = true := by
  change r78_exceptBoundOK s8_377Tab s8_377PackedNode8 3 = true
  decide +kernel
theorem s8_377PackedNode8Links : r78_scalarLinks s8_377Nodes 8 = true := by decide +kernel
theorem s8_377PackedNode8Guard : r78_packExcept 377 s8_377Packed s8_377PackedNode8 3 0 377 = true := by decide +kernel
theorem s8_377PackedNode8Cov (y : Nat) (hy : y < s8_377Tab.d) (ho : y ∉ s8_377Nodes[8]!.vs.toFinset)
    (hs : s8_377Cuts[8]! < r78_cross s8_377Tab s8_377Nodes[8]!.vs.toFinset y) :
    y ∈ s8_377Nodes[8]!.ys ∨ y ∈ s8_377Nodes[8]!.children.map Prod.fst := by
  change y < 377 at hy
  change 3 < r78_cross s8_377Tab s8_377Nodes[8]!.vs.toFinset y at hs
  rw [s8_377PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_377PackedNode8.vs, a < s8_377Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_377PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_377Tab s8_377Packed s8_377PackedSpec s8_377PackedNode8 hr s8_377PackedNode8Nodup
      (P:=3) (lo:=0) (len:=377) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_377PackedNode8Guard ho hs

end SunDistinctPowers.EightLocal.R78
