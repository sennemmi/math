import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode24 : ScalarNode := ⟨[1,4,24,96],[49,48,2],[],[(72,23)]⟩
theorem s8_143PackedNode24Eq : s8_143Nodes[24]! = s8_143PackedNode24 := rfl
theorem s8_143PackedNode24Nodup : s8_143PackedNode24.vs.Nodup := by decide +kernel
theorem s8_143PackedNode24RangeB : (s8_143PackedNode24.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode24Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[24]! s8_143Cuts[24]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode24 5 = true
  decide +kernel
theorem s8_143PackedNode24Links : r78_scalarLinks s8_143Nodes 24 = true := by decide +kernel
theorem s8_143PackedNode24Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode24 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode24Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[24]!.vs.toFinset)
    (hs : s8_143Cuts[24]! < r78_cross s8_143Tab s8_143Nodes[24]!.vs.toFinset y) :
    y ∈ s8_143Nodes[24]!.ys ∨ y ∈ s8_143Nodes[24]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[24]!.vs.toFinset y at hs
  rw [s8_143PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode24.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode24 hr s8_143PackedNode24Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode24Guard ho hs

def s8_143PackedNode25 : ScalarNode := ⟨[1,4,24,72],[],[],[(96,23)]⟩
theorem s8_143PackedNode25Eq : s8_143Nodes[25]! = s8_143PackedNode25 := rfl
theorem s8_143PackedNode25Nodup : s8_143PackedNode25.vs.Nodup := by decide +kernel
theorem s8_143PackedNode25RangeB : (s8_143PackedNode25.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode25Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[25]! s8_143Cuts[25]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode25 6 = true
  decide +kernel
theorem s8_143PackedNode25Links : r78_scalarLinks s8_143Nodes 25 = true := by decide +kernel
theorem s8_143PackedNode25Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode25 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode25Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[25]!.vs.toFinset)
    (hs : s8_143Cuts[25]! < r78_cross s8_143Tab s8_143Nodes[25]!.vs.toFinset y) :
    y ∈ s8_143Nodes[25]!.ys ∨ y ∈ s8_143Nodes[25]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[25]!.vs.toFinset y at hs
  rw [s8_143PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode25.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode25 hr s8_143PackedNode25Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode25Guard ho hs

def s8_143PackedNode26 : ScalarNode := ⟨[1,4,24,49,96],[48,2,98],[],[(72,22)]⟩
theorem s8_143PackedNode26Eq : s8_143Nodes[26]! = s8_143PackedNode26 := rfl
theorem s8_143PackedNode26Nodup : s8_143PackedNode26.vs.Nodup := by decide +kernel
theorem s8_143PackedNode26RangeB : (s8_143PackedNode26.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode26Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[26]! s8_143Cuts[26]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode26 6 = true
  decide +kernel
theorem s8_143PackedNode26Links : r78_scalarLinks s8_143Nodes 26 = true := by decide +kernel
theorem s8_143PackedNode26Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode26 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode26Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[26]!.vs.toFinset)
    (hs : s8_143Cuts[26]! < r78_cross s8_143Tab s8_143Nodes[26]!.vs.toFinset y) :
    y ∈ s8_143Nodes[26]!.ys ∨ y ∈ s8_143Nodes[26]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[26]!.vs.toFinset y at hs
  rw [s8_143PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode26.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode26 hr s8_143PackedNode26Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode26Guard ho hs

def s8_143PackedNode27 : ScalarNode := ⟨[1,4,24,49],[72,48,8,2],[],[(96,26)]⟩
theorem s8_143PackedNode27Eq : s8_143Nodes[27]! = s8_143PackedNode27 := rfl
theorem s8_143PackedNode27Nodup : s8_143PackedNode27.vs.Nodup := by decide +kernel
theorem s8_143PackedNode27RangeB : (s8_143PackedNode27.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode27Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[27]! s8_143Cuts[27]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode27 5 = true
  decide +kernel
theorem s8_143PackedNode27Links : r78_scalarLinks s8_143Nodes 27 = true := by decide +kernel
theorem s8_143PackedNode27Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode27 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode27Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[27]!.vs.toFinset)
    (hs : s8_143Cuts[27]! < r78_cross s8_143Tab s8_143Nodes[27]!.vs.toFinset y) :
    y ∈ s8_143Nodes[27]!.ys ∨ y ∈ s8_143Nodes[27]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[27]!.vs.toFinset y at hs
  rw [s8_143PackedNode27Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode27.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode27RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode27 hr s8_143PackedNode27Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode27Guard ho hs

end SunDistinctPowers.EightLocal.R78
