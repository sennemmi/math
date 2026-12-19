import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode8 : ScalarNode := ⟨[1,32,114],[],[],[]⟩
theorem s7_221PackedNode8Eq : s7_221Nodes[8]! = s7_221PackedNode8 := rfl
theorem s7_221PackedNode8Nodup : s7_221PackedNode8.vs.Nodup := by decide +kernel
theorem s7_221PackedNode8RangeB : (s7_221PackedNode8.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode8Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[8]! s7_221Cuts[8]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode8 4 = true
  decide +kernel
theorem s7_221PackedNode8Links : r78_scalarLinks s7_221Nodes 8 = true := by decide +kernel
theorem s7_221PackedNode8Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode8 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode8Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[8]!.vs.toFinset)
    (hs : s7_221Cuts[8]! < r78_cross s7_221Tab s7_221Nodes[8]!.vs.toFinset y) :
    y ∈ s7_221Nodes[8]!.ys ∨ y ∈ s7_221Nodes[8]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[8]!.vs.toFinset y at hs
  rw [s7_221PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode8.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode8RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode8 hr s7_221PackedNode8Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode8Guard ho hs

def s7_221PackedNode9 : ScalarNode := ⟨[1,32,167],[],[],[]⟩
theorem s7_221PackedNode9Eq : s7_221Nodes[9]! = s7_221PackedNode9 := rfl
theorem s7_221PackedNode9Nodup : s7_221PackedNode9.vs.Nodup := by decide +kernel
theorem s7_221PackedNode9RangeB : (s7_221PackedNode9.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode9Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[9]! s7_221Cuts[9]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode9 4 = true
  decide +kernel
theorem s7_221PackedNode9Links : r78_scalarLinks s7_221Nodes 9 = true := by decide +kernel
theorem s7_221PackedNode9Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode9 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode9Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[9]!.vs.toFinset)
    (hs : s7_221Cuts[9]! < r78_cross s7_221Tab s7_221Nodes[9]!.vs.toFinset y) :
    y ∈ s7_221Nodes[9]!.ys ∨ y ∈ s7_221Nodes[9]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[9]!.vs.toFinset y at hs
  rw [s7_221PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode9.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode9RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode9 hr s7_221PackedNode9Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode9Guard ho hs

end SunDistinctPowers.EightLocal.R78
