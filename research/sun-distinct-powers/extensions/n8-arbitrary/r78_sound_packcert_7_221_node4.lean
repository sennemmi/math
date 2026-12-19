import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode4 : ScalarNode := ⟨[1,7,178],[114,45,3,2],[],[]⟩
theorem s7_221PackedNode4Eq : s7_221Nodes[4]! = s7_221PackedNode4 := rfl
theorem s7_221PackedNode4Nodup : s7_221PackedNode4.vs.Nodup := by decide +kernel
theorem s7_221PackedNode4RangeB : (s7_221PackedNode4.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode4Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[4]! s7_221Cuts[4]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode4 3 = true
  decide +kernel
theorem s7_221PackedNode4Links : r78_scalarLinks s7_221Nodes 4 = true := by decide +kernel
theorem s7_221PackedNode4Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode4 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode4Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[4]!.vs.toFinset)
    (hs : s7_221Cuts[4]! < r78_cross s7_221Tab s7_221Nodes[4]!.vs.toFinset y) :
    y ∈ s7_221Nodes[4]!.ys ∨ y ∈ s7_221Nodes[4]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[4]!.vs.toFinset y at hs
  rw [s7_221PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode4.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode4RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode4 hr s7_221PackedNode4Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode4Guard ho hs

def s7_221PackedNode5 : ScalarNode := ⟨[1,7,190],[114,76,64,2],[],[]⟩
theorem s7_221PackedNode5Eq : s7_221Nodes[5]! = s7_221PackedNode5 := rfl
theorem s7_221PackedNode5Nodup : s7_221PackedNode5.vs.Nodup := by decide +kernel
theorem s7_221PackedNode5RangeB : (s7_221PackedNode5.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode5Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[5]! s7_221Cuts[5]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode5 3 = true
  decide +kernel
theorem s7_221PackedNode5Links : r78_scalarLinks s7_221Nodes 5 = true := by decide +kernel
theorem s7_221PackedNode5Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode5 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode5Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[5]!.vs.toFinset)
    (hs : s7_221Cuts[5]! < r78_cross s7_221Tab s7_221Nodes[5]!.vs.toFinset y) :
    y ∈ s7_221Nodes[5]!.ys ∨ y ∈ s7_221Nodes[5]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[5]!.vs.toFinset y at hs
  rw [s7_221PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode5.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode5RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode5 hr s7_221PackedNode5Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode5Guard ho hs

end SunDistinctPowers.EightLocal.R78
