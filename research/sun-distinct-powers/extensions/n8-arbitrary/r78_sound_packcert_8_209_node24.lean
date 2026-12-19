import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode24 : ScalarNode := ⟨[1,3,8,53],[106,6,4,105],[],[(2,23)]⟩
theorem s8_209PackedNode24Eq : s8_209Nodes[24]! = s8_209PackedNode24 := rfl
theorem s8_209PackedNode24Nodup : s8_209PackedNode24.vs.Nodup := by decide +kernel
theorem s8_209PackedNode24RangeB : (s8_209PackedNode24.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode24Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[24]! s8_209Cuts[24]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode24 4 = true
  decide +kernel
theorem s8_209PackedNode24Links : r78_scalarLinks s8_209Nodes 24 = true := by decide +kernel
theorem s8_209PackedNode24Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode24 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode24Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[24]!.vs.toFinset)
    (hs : s8_209Cuts[24]! < r78_cross s8_209Tab s8_209Nodes[24]!.vs.toFinset y) :
    y ∈ s8_209Nodes[24]!.ys ∨ y ∈ s8_209Nodes[24]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[24]!.vs.toFinset y at hs
  rw [s8_209PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode24.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode24 hr s8_209PackedNode24Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode24Guard ho hs

def s8_209PackedNode25 : ScalarNode := ⟨[1,8,53],[2],[],[(3,24)]⟩
theorem s8_209PackedNode25Eq : s8_209Nodes[25]! = s8_209PackedNode25 := rfl
theorem s8_209PackedNode25Nodup : s8_209PackedNode25.vs.Nodup := by decide +kernel
theorem s8_209PackedNode25RangeB : (s8_209PackedNode25.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode25Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[25]! s8_209Cuts[25]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode25 4 = true
  decide +kernel
theorem s8_209PackedNode25Links : r78_scalarLinks s8_209Nodes 25 = true := by decide +kernel
theorem s8_209PackedNode25Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode25 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode25Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[25]!.vs.toFinset)
    (hs : s8_209Cuts[25]! < r78_cross s8_209Tab s8_209Nodes[25]!.vs.toFinset y) :
    y ∈ s8_209Nodes[25]!.ys ∨ y ∈ s8_209Nodes[25]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[25]!.vs.toFinset y at hs
  rw [s8_209PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode25.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode25 hr s8_209PackedNode25Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode25Guard ho hs

def s8_209PackedNode26 : ScalarNode := ⟨[1,8,79],[4],[],[]⟩
theorem s8_209PackedNode26Eq : s8_209Nodes[26]! = s8_209PackedNode26 := rfl
theorem s8_209PackedNode26Nodup : s8_209PackedNode26.vs.Nodup := by decide +kernel
theorem s8_209PackedNode26RangeB : (s8_209PackedNode26.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode26Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[26]! s8_209Cuts[26]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode26 4 = true
  decide +kernel
theorem s8_209PackedNode26Links : r78_scalarLinks s8_209Nodes 26 = true := by decide +kernel
theorem s8_209PackedNode26Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode26 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode26Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[26]!.vs.toFinset)
    (hs : s8_209Cuts[26]! < r78_cross s8_209Tab s8_209Nodes[26]!.vs.toFinset y) :
    y ∈ s8_209Nodes[26]!.ys ∨ y ∈ s8_209Nodes[26]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[26]!.vs.toFinset y at hs
  rw [s8_209PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode26.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode26 hr s8_209PackedNode26Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode26Guard ho hs

def s8_209PackedNode27 : ScalarNode := ⟨[1,8,90],[4],[],[]⟩
theorem s8_209PackedNode27Eq : s8_209Nodes[27]! = s8_209PackedNode27 := rfl
theorem s8_209PackedNode27Nodup : s8_209PackedNode27.vs.Nodup := by decide +kernel
theorem s8_209PackedNode27RangeB : (s8_209PackedNode27.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode27Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[27]! s8_209Cuts[27]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode27 4 = true
  decide +kernel
theorem s8_209PackedNode27Links : r78_scalarLinks s8_209Nodes 27 = true := by decide +kernel
theorem s8_209PackedNode27Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode27 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode27Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[27]!.vs.toFinset)
    (hs : s8_209Cuts[27]! < r78_cross s8_209Tab s8_209Nodes[27]!.vs.toFinset y) :
    y ∈ s8_209Nodes[27]!.ys ∨ y ∈ s8_209Nodes[27]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[27]!.vs.toFinset y at hs
  rw [s8_209PackedNode27Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode27.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode27RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode27 hr s8_209PackedNode27Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode27Guard ho hs

end SunDistinctPowers.EightLocal.R78
