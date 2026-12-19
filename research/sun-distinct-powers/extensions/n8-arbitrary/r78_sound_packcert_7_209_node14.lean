import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode14 : ScalarNode := ⟨[1,72,90],[180,108,60,36],[],[]⟩
theorem s7_209PackedNode14Eq : s7_209Nodes[14]! = s7_209PackedNode14 := rfl
theorem s7_209PackedNode14Nodup : s7_209PackedNode14.vs.Nodup := by decide +kernel
theorem s7_209PackedNode14RangeB : (s7_209PackedNode14.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode14Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[14]! s7_209Cuts[14]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode14 3 = true
  decide +kernel
theorem s7_209PackedNode14Links : r78_scalarLinks s7_209Nodes 14 = true := by decide +kernel
theorem s7_209PackedNode14Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode14 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode14Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[14]!.vs.toFinset)
    (hs : s7_209Cuts[14]! < r78_cross s7_209Tab s7_209Nodes[14]!.vs.toFinset y) :
    y ∈ s7_209Nodes[14]!.ys ∨ y ∈ s7_209Nodes[14]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[14]!.vs.toFinset y at hs
  rw [s7_209PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode14.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode14RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode14 hr s7_209PackedNode14Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode14Guard ho hs

end SunDistinctPowers.EightLocal.R78
