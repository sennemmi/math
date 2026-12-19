import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode2 : ScalarNode := ⟨[1,7,45],[178,114,76,2],[],[]⟩
theorem s7_221PackedNode2Eq : s7_221Nodes[2]! = s7_221PackedNode2 := rfl
theorem s7_221PackedNode2Nodup : s7_221PackedNode2.vs.Nodup := by decide +kernel
theorem s7_221PackedNode2RangeB : (s7_221PackedNode2.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode2Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[2]! s7_221Cuts[2]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode2 3 = true
  decide +kernel
theorem s7_221PackedNode2Links : r78_scalarLinks s7_221Nodes 2 = true := by decide +kernel
theorem s7_221PackedNode2Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode2 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode2Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[2]!.vs.toFinset)
    (hs : s7_221Cuts[2]! < r78_cross s7_221Tab s7_221Nodes[2]!.vs.toFinset y) :
    y ∈ s7_221Nodes[2]!.ys ∨ y ∈ s7_221Nodes[2]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[2]!.vs.toFinset y at hs
  rw [s7_221PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode2.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode2 hr s7_221PackedNode2Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode2Guard ho hs

def s7_221PackedNode3 : ScalarNode := ⟨[1,7,64],[190,114,3,2],[],[]⟩
theorem s7_221PackedNode3Eq : s7_221Nodes[3]! = s7_221PackedNode3 := rfl
theorem s7_221PackedNode3Nodup : s7_221PackedNode3.vs.Nodup := by decide +kernel
theorem s7_221PackedNode3RangeB : (s7_221PackedNode3.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode3Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[3]! s7_221Cuts[3]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode3 3 = true
  decide +kernel
theorem s7_221PackedNode3Links : r78_scalarLinks s7_221Nodes 3 = true := by decide +kernel
theorem s7_221PackedNode3Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode3 3 0 221 = true := by decide +kernel
theorem s7_221PackedNode3Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[3]!.vs.toFinset)
    (hs : s7_221Cuts[3]! < r78_cross s7_221Tab s7_221Nodes[3]!.vs.toFinset y) :
    y ∈ s7_221Nodes[3]!.ys ∨ y ∈ s7_221Nodes[3]!.children.map Prod.fst := by
  change y < 221 at hy
  change 3 < r78_cross s7_221Tab s7_221Nodes[3]!.vs.toFinset y at hs
  rw [s7_221PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode3.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode3RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode3 hr s7_221PackedNode3Nodup
      (P:=3) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
