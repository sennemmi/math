import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode6 : ScalarNode := ⟨[1,32,57],[],[],[]⟩
theorem s7_221PackedNode6Eq : s7_221Nodes[6]! = s7_221PackedNode6 := rfl
theorem s7_221PackedNode6Nodup : s7_221PackedNode6.vs.Nodup := by decide +kernel
theorem s7_221PackedNode6RangeB : (s7_221PackedNode6.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode6Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[6]! s7_221Cuts[6]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode6 4 = true
  decide +kernel
theorem s7_221PackedNode6Links : r78_scalarLinks s7_221Nodes 6 = true := by decide +kernel
theorem s7_221PackedNode6Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode6 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode6Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[6]!.vs.toFinset)
    (hs : s7_221Cuts[6]! < r78_cross s7_221Tab s7_221Nodes[6]!.vs.toFinset y) :
    y ∈ s7_221Nodes[6]!.ys ∨ y ∈ s7_221Nodes[6]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[6]!.vs.toFinset y at hs
  rw [s7_221PackedNode6Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode6.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode6RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode6 hr s7_221PackedNode6Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode6Guard ho hs

def s7_221PackedNode7 : ScalarNode := ⟨[1,32,113],[],[],[]⟩
theorem s7_221PackedNode7Eq : s7_221Nodes[7]! = s7_221PackedNode7 := rfl
theorem s7_221PackedNode7Nodup : s7_221PackedNode7.vs.Nodup := by decide +kernel
theorem s7_221PackedNode7RangeB : (s7_221PackedNode7.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode7Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[7]! s7_221Cuts[7]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode7 4 = true
  decide +kernel
theorem s7_221PackedNode7Links : r78_scalarLinks s7_221Nodes 7 = true := by decide +kernel
theorem s7_221PackedNode7Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode7 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode7Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[7]!.vs.toFinset)
    (hs : s7_221Cuts[7]! < r78_cross s7_221Tab s7_221Nodes[7]!.vs.toFinset y) :
    y ∈ s7_221Nodes[7]!.ys ∨ y ∈ s7_221Nodes[7]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[7]!.vs.toFinset y at hs
  rw [s7_221PackedNode7Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode7.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode7RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode7 hr s7_221PackedNode7Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode7Guard ho hs

end SunDistinctPowers.EightLocal.R78
