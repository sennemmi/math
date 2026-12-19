import r78_sound_packcert_7_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_187PackedNode2 : ScalarNode := ⟨[1,7,141],[127,95,94,3],[],[]⟩
theorem s7_187PackedNode2Eq : s7_187Nodes[2]! = s7_187PackedNode2 := rfl
theorem s7_187PackedNode2Nodup : s7_187PackedNode2.vs.Nodup := by decide +kernel
theorem s7_187PackedNode2RangeB : (s7_187PackedNode2.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s7_187PackedNode2Bound : r78_exceptBoundOK s7_187Tab s7_187Nodes[2]! s7_187Cuts[2]! = true := by
  change r78_exceptBoundOK s7_187Tab s7_187PackedNode2 3 = true
  decide +kernel
theorem s7_187PackedNode2Links : r78_scalarLinks s7_187Nodes 2 = true := by decide +kernel
theorem s7_187PackedNode2Guard : r78_packExcept 187 s7_187Packed s7_187PackedNode2 3 0 187 = true := by decide +kernel
theorem s7_187PackedNode2Cov (y : Nat) (hy : y < s7_187Tab.d) (ho : y ∉ s7_187Nodes[2]!.vs.toFinset)
    (hs : s7_187Cuts[2]! < r78_cross s7_187Tab s7_187Nodes[2]!.vs.toFinset y) :
    y ∈ s7_187Nodes[2]!.ys ∨ y ∈ s7_187Nodes[2]!.children.map Prod.fst := by
  change y < 187 at hy
  change 3 < r78_cross s7_187Tab s7_187Nodes[2]!.vs.toFinset y at hs
  rw [s7_187PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_187PackedNode2.vs, a < s7_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_187PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_187Tab s7_187Packed s7_187PackedSpec s7_187PackedNode2 hr s7_187PackedNode2Nodup
      (P:=3) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_187PackedNode2Guard ho hs

end SunDistinctPowers.EightLocal.R78
