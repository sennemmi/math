import r78_sound_packcert_7_319_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_319PackedNode4 : ScalarNode := ⟨[1,92,163],[],[],[]⟩
theorem s7_319PackedNode4Eq : s7_319Nodes[4]! = s7_319PackedNode4 := rfl
theorem s7_319PackedNode4Nodup : s7_319PackedNode4.vs.Nodup := by decide +kernel
theorem s7_319PackedNode4RangeB : (s7_319PackedNode4.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s7_319PackedNode4Bound : r78_exceptBoundOK s7_319Tab s7_319Nodes[4]! s7_319Cuts[4]! = true := by
  change r78_exceptBoundOK s7_319Tab s7_319PackedNode4 4 = true
  decide +kernel
theorem s7_319PackedNode4Links : r78_scalarLinks s7_319Nodes 4 = true := by decide +kernel
theorem s7_319PackedNode4Guard : r78_packExcept 319 s7_319Packed s7_319PackedNode4 4 0 319 = true := by decide +kernel
theorem s7_319PackedNode4Cov (y : Nat) (hy : y < s7_319Tab.d) (ho : y ∉ s7_319Nodes[4]!.vs.toFinset)
    (hs : s7_319Cuts[4]! < r78_cross s7_319Tab s7_319Nodes[4]!.vs.toFinset y) :
    y ∈ s7_319Nodes[4]!.ys ∨ y ∈ s7_319Nodes[4]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s7_319Tab s7_319Nodes[4]!.vs.toFinset y at hs
  rw [s7_319PackedNode4Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_319PackedNode4.vs, a < s7_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_319PackedNode4RangeB a ha)
  apply r78_packExcept_spec s7_319Tab s7_319Packed s7_319PackedSpec s7_319PackedNode4 hr s7_319PackedNode4Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_319PackedNode4Guard ho hs

end SunDistinctPowers.EightLocal.R78
