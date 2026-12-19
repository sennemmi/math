import r78_sound_packcert_7_319_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_319PackedNode2 : ScalarNode := ⟨[1,46,163],[],[],[]⟩
theorem s7_319PackedNode2Eq : s7_319Nodes[2]! = s7_319PackedNode2 := rfl
theorem s7_319PackedNode2Nodup : s7_319PackedNode2.vs.Nodup := by decide +kernel
theorem s7_319PackedNode2RangeB : (s7_319PackedNode2.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s7_319PackedNode2Bound : r78_exceptBoundOK s7_319Tab s7_319Nodes[2]! s7_319Cuts[2]! = true := by
  change r78_exceptBoundOK s7_319Tab s7_319PackedNode2 4 = true
  decide +kernel
theorem s7_319PackedNode2Links : r78_scalarLinks s7_319Nodes 2 = true := by decide +kernel
theorem s7_319PackedNode2Guard : r78_packExcept 319 s7_319Packed s7_319PackedNode2 4 0 319 = true := by decide +kernel
theorem s7_319PackedNode2Cov (y : Nat) (hy : y < s7_319Tab.d) (ho : y ∉ s7_319Nodes[2]!.vs.toFinset)
    (hs : s7_319Cuts[2]! < r78_cross s7_319Tab s7_319Nodes[2]!.vs.toFinset y) :
    y ∈ s7_319Nodes[2]!.ys ∨ y ∈ s7_319Nodes[2]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s7_319Tab s7_319Nodes[2]!.vs.toFinset y at hs
  rw [s7_319PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_319PackedNode2.vs, a < s7_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_319PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_319Tab s7_319Packed s7_319PackedSpec s7_319PackedNode2 hr s7_319PackedNode2Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_319PackedNode2Guard ho hs

def s7_319PackedNode3 : ScalarNode := ⟨[1,46,241],[],[],[]⟩
theorem s7_319PackedNode3Eq : s7_319Nodes[3]! = s7_319PackedNode3 := rfl
theorem s7_319PackedNode3Nodup : s7_319PackedNode3.vs.Nodup := by decide +kernel
theorem s7_319PackedNode3RangeB : (s7_319PackedNode3.vs.all (fun a => decide (a < 319))) = true := by decide +kernel
theorem s7_319PackedNode3Bound : r78_exceptBoundOK s7_319Tab s7_319Nodes[3]! s7_319Cuts[3]! = true := by
  change r78_exceptBoundOK s7_319Tab s7_319PackedNode3 4 = true
  decide +kernel
theorem s7_319PackedNode3Links : r78_scalarLinks s7_319Nodes 3 = true := by decide +kernel
theorem s7_319PackedNode3Guard : r78_packExcept 319 s7_319Packed s7_319PackedNode3 4 0 319 = true := by decide +kernel
theorem s7_319PackedNode3Cov (y : Nat) (hy : y < s7_319Tab.d) (ho : y ∉ s7_319Nodes[3]!.vs.toFinset)
    (hs : s7_319Cuts[3]! < r78_cross s7_319Tab s7_319Nodes[3]!.vs.toFinset y) :
    y ∈ s7_319Nodes[3]!.ys ∨ y ∈ s7_319Nodes[3]!.children.map Prod.fst := by
  change y < 319 at hy
  change 4 < r78_cross s7_319Tab s7_319Nodes[3]!.vs.toFinset y at hs
  rw [s7_319PackedNode3Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_319PackedNode3.vs, a < s7_319Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_319PackedNode3RangeB a ha)
  apply r78_packExcept_spec s7_319Tab s7_319Packed s7_319PackedSpec s7_319PackedNode3 hr s7_319PackedNode3Nodup
      (P:=4) (lo:=0) (len:=319) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_319PackedNode3Guard ho hs

end SunDistinctPowers.EightLocal.R78
