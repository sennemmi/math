import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode12 : ScalarNode := ⟨[1,57,89],[],[],[]⟩
theorem s7_221PackedNode12Eq : s7_221Nodes[12]! = s7_221PackedNode12 := rfl
theorem s7_221PackedNode12Nodup : s7_221PackedNode12.vs.Nodup := by decide +kernel
theorem s7_221PackedNode12RangeB : (s7_221PackedNode12.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode12Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[12]! s7_221Cuts[12]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode12 4 = true
  decide +kernel
theorem s7_221PackedNode12Links : r78_scalarLinks s7_221Nodes 12 = true := by decide +kernel
theorem s7_221PackedNode12Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode12 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode12Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[12]!.vs.toFinset)
    (hs : s7_221Cuts[12]! < r78_cross s7_221Tab s7_221Nodes[12]!.vs.toFinset y) :
    y ∈ s7_221Nodes[12]!.ys ∨ y ∈ s7_221Nodes[12]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[12]!.vs.toFinset y at hs
  rw [s7_221PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode12.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode12RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode12 hr s7_221PackedNode12Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode12Guard ho hs

def s7_221PackedNode13 : ScalarNode := ⟨[1,57,95],[],[],[]⟩
theorem s7_221PackedNode13Eq : s7_221Nodes[13]! = s7_221PackedNode13 := rfl
theorem s7_221PackedNode13Nodup : s7_221PackedNode13.vs.Nodup := by decide +kernel
theorem s7_221PackedNode13RangeB : (s7_221PackedNode13.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode13Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[13]! s7_221Cuts[13]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode13 4 = true
  decide +kernel
theorem s7_221PackedNode13Links : r78_scalarLinks s7_221Nodes 13 = true := by decide +kernel
theorem s7_221PackedNode13Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode13 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode13Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[13]!.vs.toFinset)
    (hs : s7_221Cuts[13]! < r78_cross s7_221Tab s7_221Nodes[13]!.vs.toFinset y) :
    y ∈ s7_221Nodes[13]!.ys ∨ y ∈ s7_221Nodes[13]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[13]!.vs.toFinset y at hs
  rw [s7_221PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode13.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode13RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode13 hr s7_221PackedNode13Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode13Guard ho hs

end SunDistinctPowers.EightLocal.R78
