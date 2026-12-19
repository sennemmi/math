import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode84 : ScalarNode := ⟨[1,75,120],[],[],[]⟩
theorem s8_143PackedNode84Eq : s8_143Nodes[84]! = s8_143PackedNode84 := rfl
theorem s8_143PackedNode84Nodup : s8_143PackedNode84.vs.Nodup := by decide +kernel
theorem s8_143PackedNode84RangeB : (s8_143PackedNode84.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode84Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[84]! s8_143Cuts[84]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode84 4 = true
  decide +kernel
theorem s8_143PackedNode84Links : r78_scalarLinks s8_143Nodes 84 = true := by decide +kernel
theorem s8_143PackedNode84Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode84 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode84Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[84]!.vs.toFinset)
    (hs : s8_143Cuts[84]! < r78_cross s8_143Tab s8_143Nodes[84]!.vs.toFinset y) :
    y ∈ s8_143Nodes[84]!.ys ∨ y ∈ s8_143Nodes[84]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[84]!.vs.toFinset y at hs
  rw [s8_143PackedNode84Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode84.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode84RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode84 hr s8_143PackedNode84Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode84Guard ho hs

end SunDistinctPowers.EightLocal.R78
