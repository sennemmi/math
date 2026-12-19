import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode10 : ScalarNode := ⟨[1,38,95],[],[],[]⟩
theorem s7_221PackedNode10Eq : s7_221Nodes[10]! = s7_221PackedNode10 := rfl
theorem s7_221PackedNode10Nodup : s7_221PackedNode10.vs.Nodup := by decide +kernel
theorem s7_221PackedNode10RangeB : (s7_221PackedNode10.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode10Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[10]! s7_221Cuts[10]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode10 4 = true
  decide +kernel
theorem s7_221PackedNode10Links : r78_scalarLinks s7_221Nodes 10 = true := by decide +kernel
theorem s7_221PackedNode10Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode10 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode10Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[10]!.vs.toFinset)
    (hs : s7_221Cuts[10]! < r78_cross s7_221Tab s7_221Nodes[10]!.vs.toFinset y) :
    y ∈ s7_221Nodes[10]!.ys ∨ y ∈ s7_221Nodes[10]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[10]!.vs.toFinset y at hs
  rw [s7_221PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode10.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode10RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode10 hr s7_221PackedNode10Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode10Guard ho hs

def s7_221PackedNode11 : ScalarNode := ⟨[1,38,133],[],[],[]⟩
theorem s7_221PackedNode11Eq : s7_221Nodes[11]! = s7_221PackedNode11 := rfl
theorem s7_221PackedNode11Nodup : s7_221PackedNode11.vs.Nodup := by decide +kernel
theorem s7_221PackedNode11RangeB : (s7_221PackedNode11.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode11Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[11]! s7_221Cuts[11]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode11 4 = true
  decide +kernel
theorem s7_221PackedNode11Links : r78_scalarLinks s7_221Nodes 11 = true := by decide +kernel
theorem s7_221PackedNode11Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode11 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode11Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[11]!.vs.toFinset)
    (hs : s7_221Cuts[11]! < r78_cross s7_221Tab s7_221Nodes[11]!.vs.toFinset y) :
    y ∈ s7_221Nodes[11]!.ys ∨ y ∈ s7_221Nodes[11]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[11]!.vs.toFinset y at hs
  rw [s7_221PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode11.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode11RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode11 hr s7_221PackedNode11Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
