import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode4 : ScalarNode := ⟨[1,7,43],[108,72,3,2],[],[]⟩
theorem s7_209PackedNode4Eq : s7_209Nodes[4]! = s7_209PackedNode4 := rfl
theorem s7_209PackedNode4Nodup : s7_209PackedNode4.vs.Nodup := by decide +kernel
theorem s7_209PackedNode4RangeB : (s7_209PackedNode4.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode4Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[4]! s7_209Cuts[4]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode4 3 = true
  decide +kernel
theorem s7_209PackedNode4Links : r78_scalarLinks s7_209Nodes 4 = true := by decide +kernel
theorem s7_209PackedNode4Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode4 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode4Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[4]!.vs.toFinset)
    (hs : s7_209Cuts[4]! < r78_cross s7_209Tab s7_209Nodes[4]!.vs.toFinset y) :
    y ∈ s7_209Nodes[4]!.ys ∨ y ∈ s7_209Nodes[4]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[4]!.vs.toFinset y at hs
  rw [s7_209PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode4.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode4RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode4 hr s7_209PackedNode4Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode4Guard ho hs

def s7_209PackedNode5 : ScalarNode := ⟨[1,7,180],[108,72,3,2],[],[]⟩
theorem s7_209PackedNode5Eq : s7_209Nodes[5]! = s7_209PackedNode5 := rfl
theorem s7_209PackedNode5Nodup : s7_209PackedNode5.vs.Nodup := by decide +kernel
theorem s7_209PackedNode5RangeB : (s7_209PackedNode5.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode5Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[5]! s7_209Cuts[5]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode5 3 = true
  decide +kernel
theorem s7_209PackedNode5Links : r78_scalarLinks s7_209Nodes 5 = true := by decide +kernel
theorem s7_209PackedNode5Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode5 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode5Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[5]!.vs.toFinset)
    (hs : s7_209Cuts[5]! < r78_cross s7_209Tab s7_209Nodes[5]!.vs.toFinset y) :
    y ∈ s7_209Nodes[5]!.ys ∨ y ∈ s7_209Nodes[5]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[5]!.vs.toFinset y at hs
  rw [s7_209PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode5.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode5RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode5 hr s7_209PackedNode5Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode5Guard ho hs

end SunDistinctPowers.EightLocal.R78
