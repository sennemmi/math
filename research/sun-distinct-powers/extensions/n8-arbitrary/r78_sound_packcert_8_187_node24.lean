import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode24 : ScalarNode := ⟨[1,4,126,156],[125,94,2],[],[(63,23)]⟩
theorem s8_187PackedNode24Eq : s8_187Nodes[24]! = s8_187PackedNode24 := rfl
theorem s8_187PackedNode24Nodup : s8_187PackedNode24.vs.Nodup := by decide +kernel
theorem s8_187PackedNode24RangeB : (s8_187PackedNode24.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode24Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[24]! s8_187Cuts[24]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode24 5 = true
  decide +kernel
theorem s8_187PackedNode24Links : r78_scalarLinks s8_187Nodes 24 = true := by decide +kernel
theorem s8_187PackedNode24Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode24 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode24Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[24]!.vs.toFinset)
    (hs : s8_187Cuts[24]! < r78_cross s8_187Tab s8_187Nodes[24]!.vs.toFinset y) :
    y ∈ s8_187Nodes[24]!.ys ∨ y ∈ s8_187Nodes[24]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[24]!.vs.toFinset y at hs
  rw [s8_187PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode24.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode24 hr s8_187PackedNode24Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode24Guard ho hs

def s8_187PackedNode25 : ScalarNode := ⟨[1,4,63,94,125,126,156],[2],[],[]⟩
theorem s8_187PackedNode25Eq : s8_187Nodes[25]! = s8_187PackedNode25 := rfl
theorem s8_187PackedNode25Nodup : s8_187PackedNode25.vs.Nodup := by decide +kernel
theorem s8_187PackedNode25RangeB : (s8_187PackedNode25.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode25Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[25]! s8_187Cuts[25]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode25 9 = true
  decide +kernel
theorem s8_187PackedNode25Links : r78_scalarLinks s8_187Nodes 25 = true := by decide +kernel
theorem s8_187PackedNode25Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode25 9 0 187 = true := by decide +kernel
theorem s8_187PackedNode25Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[25]!.vs.toFinset)
    (hs : s8_187Cuts[25]! < r78_cross s8_187Tab s8_187Nodes[25]!.vs.toFinset y) :
    y ∈ s8_187Nodes[25]!.ys ∨ y ∈ s8_187Nodes[25]!.children.map Prod.fst := by
  change y < 187 at hy
  change 9 < r78_cross s8_187Tab s8_187Nodes[25]!.vs.toFinset y at hs
  rw [s8_187PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode25.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode25 hr s8_187PackedNode25Nodup
      (P:=9) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode25Guard ho hs

def s8_187PackedNode26 : ScalarNode := ⟨[1,4,63,94,126,156],[2],[],[(125,25)]⟩
theorem s8_187PackedNode26Eq : s8_187Nodes[26]! = s8_187PackedNode26 := rfl
theorem s8_187PackedNode26Nodup : s8_187PackedNode26.vs.Nodup := by decide +kernel
theorem s8_187PackedNode26RangeB : (s8_187PackedNode26.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode26Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[26]! s8_187Cuts[26]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode26 7 = true
  decide +kernel
theorem s8_187PackedNode26Links : r78_scalarLinks s8_187Nodes 26 = true := by decide +kernel
theorem s8_187PackedNode26Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode26 7 0 187 = true := by decide +kernel
theorem s8_187PackedNode26Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[26]!.vs.toFinset)
    (hs : s8_187Cuts[26]! < r78_cross s8_187Tab s8_187Nodes[26]!.vs.toFinset y) :
    y ∈ s8_187Nodes[26]!.ys ∨ y ∈ s8_187Nodes[26]!.children.map Prod.fst := by
  change y < 187 at hy
  change 7 < r78_cross s8_187Tab s8_187Nodes[26]!.vs.toFinset y at hs
  rw [s8_187PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode26.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode26 hr s8_187PackedNode26Nodup
      (P:=7) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode26Guard ho hs

def s8_187PackedNode27 : ScalarNode := ⟨[1,4,63,94,156],[125,2,47],[],[(126,26)]⟩
theorem s8_187PackedNode27Eq : s8_187Nodes[27]! = s8_187PackedNode27 := rfl
theorem s8_187PackedNode27Nodup : s8_187PackedNode27.vs.Nodup := by decide +kernel
theorem s8_187PackedNode27RangeB : (s8_187PackedNode27.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode27Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[27]! s8_187Cuts[27]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode27 6 = true
  decide +kernel
theorem s8_187PackedNode27Links : r78_scalarLinks s8_187Nodes 27 = true := by decide +kernel
theorem s8_187PackedNode27Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode27 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode27Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[27]!.vs.toFinset)
    (hs : s8_187Cuts[27]! < r78_cross s8_187Tab s8_187Nodes[27]!.vs.toFinset y) :
    y ∈ s8_187Nodes[27]!.ys ∨ y ∈ s8_187Nodes[27]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[27]!.vs.toFinset y at hs
  rw [s8_187PackedNode27Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode27.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode27RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode27 hr s8_187PackedNode27Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode27Guard ho hs

end SunDistinctPowers.EightLocal.R78
