import r78_sound_packcert_8_299_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_299PackedNode4 : ScalarNode := ⟨[1,8,180],[4,3,2],[],[]⟩
theorem s8_299PackedNode4Eq : s8_299Nodes[4]! = s8_299PackedNode4 := rfl
theorem s8_299PackedNode4Nodup : s8_299PackedNode4.vs.Nodup := by decide +kernel
theorem s8_299PackedNode4RangeB : (s8_299PackedNode4.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode4Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[4]! s8_299Cuts[4]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode4 3 = true
  decide +kernel
theorem s8_299PackedNode4Links : r78_scalarLinks s8_299Nodes 4 = true := by decide +kernel
theorem s8_299PackedNode4Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode4 3 0 299 = true := by decide +kernel
theorem s8_299PackedNode4Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[4]!.vs.toFinset)
    (hs : s8_299Cuts[4]! < r78_cross s8_299Tab s8_299Nodes[4]!.vs.toFinset y) :
    y ∈ s8_299Nodes[4]!.ys ∨ y ∈ s8_299Nodes[4]!.children.map Prod.fst := by
  change y < 299 at hy
  change 3 < r78_cross s8_299Tab s8_299Nodes[4]!.vs.toFinset y at hs
  rw [s8_299PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode4.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode4RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode4 hr s8_299PackedNode4Nodup
      (P:=3) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode4Guard ho hs

def s8_299PackedNode5 : ScalarNode := ⟨[1,8,262],[],[],[]⟩
theorem s8_299PackedNode5Eq : s8_299Nodes[5]! = s8_299PackedNode5 := rfl
theorem s8_299PackedNode5Nodup : s8_299PackedNode5.vs.Nodup := by decide +kernel
theorem s8_299PackedNode5RangeB : (s8_299PackedNode5.vs.all (fun a => decide (a < 299))) = true := by decide +kernel
theorem s8_299PackedNode5Bound : r78_exceptBoundOK s8_299Tab s8_299Nodes[5]! s8_299Cuts[5]! = true := by
  change r78_exceptBoundOK s8_299Tab s8_299PackedNode5 4 = true
  decide +kernel
theorem s8_299PackedNode5Links : r78_scalarLinks s8_299Nodes 5 = true := by decide +kernel
theorem s8_299PackedNode5Guard : r78_packExcept 299 s8_299Packed s8_299PackedNode5 4 0 299 = true := by decide +kernel
theorem s8_299PackedNode5Cov (y : Nat) (hy : y < s8_299Tab.d) (ho : y ∉ s8_299Nodes[5]!.vs.toFinset)
    (hs : s8_299Cuts[5]! < r78_cross s8_299Tab s8_299Nodes[5]!.vs.toFinset y) :
    y ∈ s8_299Nodes[5]!.ys ∨ y ∈ s8_299Nodes[5]!.children.map Prod.fst := by
  change y < 299 at hy
  change 4 < r78_cross s8_299Tab s8_299Nodes[5]!.vs.toFinset y at hs
  rw [s8_299PackedNode5Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_299PackedNode5.vs, a < s8_299Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_299PackedNode5RangeB a ha)
  apply r78_packExcept_spec s8_299Tab s8_299Packed s8_299PackedSpec s8_299PackedNode5 hr s8_299PackedNode5Nodup
      (P:=4) (lo:=0) (len:=299) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_299PackedNode5Guard ho hs

end SunDistinctPowers.EightLocal.R78
