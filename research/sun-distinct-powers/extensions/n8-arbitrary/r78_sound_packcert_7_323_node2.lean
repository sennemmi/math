import r78_sound_packcert_7_323_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_323PackedNode2 : ScalarNode := ⟨[1,66,231],[277,139],[],[]⟩
theorem s7_323PackedNode2Eq : s7_323Nodes[2]! = s7_323PackedNode2 := rfl
theorem s7_323PackedNode2Nodup : s7_323PackedNode2.vs.Nodup := by decide +kernel
theorem s7_323PackedNode2RangeB : (s7_323PackedNode2.vs.all (fun a => decide (a < 323))) = true := by decide +kernel
theorem s7_323PackedNode2Bound : r78_exceptBoundOK s7_323Tab s7_323Nodes[2]! s7_323Cuts[2]! = true := by
  change r78_exceptBoundOK s7_323Tab s7_323PackedNode2 3 = true
  decide +kernel
theorem s7_323PackedNode2Links : r78_scalarLinks s7_323Nodes 2 = true := by decide +kernel
theorem s7_323PackedNode2Guard : r78_packExcept 323 s7_323Packed s7_323PackedNode2 3 0 323 = true := by decide +kernel
theorem s7_323PackedNode2Cov (y : Nat) (hy : y < s7_323Tab.d) (ho : y ∉ s7_323Nodes[2]!.vs.toFinset)
    (hs : s7_323Cuts[2]! < r78_cross s7_323Tab s7_323Nodes[2]!.vs.toFinset y) :
    y ∈ s7_323Nodes[2]!.ys ∨ y ∈ s7_323Nodes[2]!.children.map Prod.fst := by
  change y < 323 at hy
  change 3 < r78_cross s7_323Tab s7_323Nodes[2]!.vs.toFinset y at hs
  rw [s7_323PackedNode2Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_323PackedNode2.vs, a < s7_323Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_323PackedNode2RangeB a ha)
  apply r78_packExcept_spec s7_323Tab s7_323Packed s7_323PackedSpec s7_323PackedNode2 hr s7_323PackedNode2Nodup
      (P:=3) (lo:=0) (len:=323) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_323PackedNode2Guard ho hs

end SunDistinctPowers.EightLocal.R78
