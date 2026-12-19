import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode8 : ScalarNode := ⟨[1,36,90],[],[],[]⟩
theorem s7_209PackedNode8Eq : s7_209Nodes[8]! = s7_209PackedNode8 := rfl
theorem s7_209PackedNode8Nodup : s7_209PackedNode8.vs.Nodup := by decide +kernel
theorem s7_209PackedNode8RangeB : (s7_209PackedNode8.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode8Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[8]! s7_209Cuts[8]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode8 4 = true
  decide +kernel
theorem s7_209PackedNode8Links : r78_scalarLinks s7_209Nodes 8 = true := by decide +kernel
theorem s7_209PackedNode8Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode8 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode8Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[8]!.vs.toFinset)
    (hs : s7_209Cuts[8]! < r78_cross s7_209Tab s7_209Nodes[8]!.vs.toFinset y) :
    y ∈ s7_209Nodes[8]!.ys ∨ y ∈ s7_209Nodes[8]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[8]!.vs.toFinset y at hs
  rw [s7_209PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode8.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode8RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode8 hr s7_209PackedNode8Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode8Guard ho hs

def s7_209PackedNode9 : ScalarNode := ⟨[1,36,126],[],[],[]⟩
theorem s7_209PackedNode9Eq : s7_209Nodes[9]! = s7_209PackedNode9 := rfl
theorem s7_209PackedNode9Nodup : s7_209PackedNode9.vs.Nodup := by decide +kernel
theorem s7_209PackedNode9RangeB : (s7_209PackedNode9.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode9Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[9]! s7_209Cuts[9]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode9 4 = true
  decide +kernel
theorem s7_209PackedNode9Links : r78_scalarLinks s7_209Nodes 9 = true := by decide +kernel
theorem s7_209PackedNode9Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode9 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode9Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[9]!.vs.toFinset)
    (hs : s7_209Cuts[9]! < r78_cross s7_209Tab s7_209Nodes[9]!.vs.toFinset y) :
    y ∈ s7_209Nodes[9]!.ys ∨ y ∈ s7_209Nodes[9]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[9]!.vs.toFinset y at hs
  rw [s7_209PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode9.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode9RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode9 hr s7_209PackedNode9Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode9Guard ho hs

end SunDistinctPowers.EightLocal.R78
