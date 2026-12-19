import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode2 : ScalarNode := ⟨[1,5,180],[141,107,3,2],[],[]⟩
theorem s7_209PackedNode2Eq : s7_209Nodes[2]! = s7_209PackedNode2 := rfl
theorem s7_209PackedNode2Nodup : s7_209PackedNode2.vs.Nodup := by decide +kernel
theorem s7_209PackedNode2RangeB : (s7_209PackedNode2.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode2Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[2]! s7_209Cuts[2]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode2 3 = true
  decide +kernel
theorem s7_209PackedNode2Links : r78_scalarLinks s7_209Nodes 2 = true := by decide +kernel
theorem s7_209PackedNode2Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode2 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode2Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[2]!.vs.toFinset)
    (hs : s7_209Cuts[2]! < r78_cross s7_209Tab s7_209Nodes[2]!.vs.toFinset y) :
    y ∈ s7_209Nodes[2]!.ys ∨ y ∈ s7_209Nodes[2]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[2]!.vs.toFinset y at hs
  rw [s7_209PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode2.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode2 hr s7_209PackedNode2Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode2Guard ho hs

def s7_209PackedNode3 : ScalarNode := ⟨[1,6,35],[105,70,3,2],[],[]⟩
theorem s7_209PackedNode3Eq : s7_209Nodes[3]! = s7_209PackedNode3 := rfl
theorem s7_209PackedNode3Nodup : s7_209PackedNode3.vs.Nodup := by decide +kernel
theorem s7_209PackedNode3RangeB : (s7_209PackedNode3.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode3Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[3]! s7_209Cuts[3]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode3 3 = true
  decide +kernel
theorem s7_209PackedNode3Links : r78_scalarLinks s7_209Nodes 3 = true := by decide +kernel
theorem s7_209PackedNode3Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode3 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode3Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[3]!.vs.toFinset)
    (hs : s7_209Cuts[3]! < r78_cross s7_209Tab s7_209Nodes[3]!.vs.toFinset y) :
    y ∈ s7_209Nodes[3]!.ys ∨ y ∈ s7_209Nodes[3]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[3]!.vs.toFinset y at hs
  rw [s7_209PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode3.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode3RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode3 hr s7_209PackedNode3Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
