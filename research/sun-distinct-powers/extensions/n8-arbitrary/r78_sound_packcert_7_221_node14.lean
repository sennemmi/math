import r78_sound_packcert_7_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_221PackedNode14 : ScalarNode := ⟨[1,95,114],[],[],[]⟩
theorem s7_221PackedNode14Eq : s7_221Nodes[14]! = s7_221PackedNode14 := rfl
theorem s7_221PackedNode14Nodup : s7_221PackedNode14.vs.Nodup := by decide +kernel
theorem s7_221PackedNode14RangeB : (s7_221PackedNode14.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s7_221PackedNode14Bound : r78_exceptBoundOK s7_221Tab s7_221Nodes[14]! s7_221Cuts[14]! = true := by
  change r78_exceptBoundOK s7_221Tab s7_221PackedNode14 4 = true
  decide +kernel
theorem s7_221PackedNode14Links : r78_scalarLinks s7_221Nodes 14 = true := by decide +kernel
theorem s7_221PackedNode14Guard : r78_packExcept 221 s7_221Packed s7_221PackedNode14 4 0 221 = true := by decide +kernel
theorem s7_221PackedNode14Cov (y : Nat) (hy : y < s7_221Tab.d) (ho : y ∉ s7_221Nodes[14]!.vs.toFinset)
    (hs : s7_221Cuts[14]! < r78_cross s7_221Tab s7_221Nodes[14]!.vs.toFinset y) :
    y ∈ s7_221Nodes[14]!.ys ∨ y ∈ s7_221Nodes[14]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s7_221Tab s7_221Nodes[14]!.vs.toFinset y at hs
  rw [s7_221PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_221PackedNode14.vs, a < s7_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_221PackedNode14RangeB a ha)
  apply r78_packExcept_spec s7_221Tab s7_221Packed s7_221PackedSpec s7_221PackedNode14 hr s7_221PackedNode14Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_221PackedNode14Guard ho hs

end SunDistinctPowers.EightLocal.R78
