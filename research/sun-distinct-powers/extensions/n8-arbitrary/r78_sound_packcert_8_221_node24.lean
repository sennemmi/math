import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode24 : ScalarNode := ⟨[1,7,56,166],[111,83,14],[],[(28,23)]⟩
theorem s8_221PackedNode24Eq : s8_221Nodes[24]! = s8_221PackedNode24 := rfl
theorem s8_221PackedNode24Nodup : s8_221PackedNode24.vs.Nodup := by decide +kernel
theorem s8_221PackedNode24RangeB : (s8_221PackedNode24.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode24Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[24]! s8_221Cuts[24]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode24 5 = true
  decide +kernel
theorem s8_221PackedNode24Links : r78_scalarLinks s8_221Nodes 24 = true := by decide +kernel
theorem s8_221PackedNode24Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode24 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode24Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[24]!.vs.toFinset)
    (hs : s8_221Cuts[24]! < r78_cross s8_221Tab s8_221Nodes[24]!.vs.toFinset y) :
    y ∈ s8_221Nodes[24]!.ys ∨ y ∈ s8_221Nodes[24]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[24]!.vs.toFinset y at hs
  rw [s8_221PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode24.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode24 hr s8_221PackedNode24Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode24Guard ho hs

def s8_221PackedNode25 : ScalarNode := ⟨[1,7,28,56],[],[],[(166,23)]⟩
theorem s8_221PackedNode25Eq : s8_221Nodes[25]! = s8_221PackedNode25 := rfl
theorem s8_221PackedNode25Nodup : s8_221PackedNode25.vs.Nodup := by decide +kernel
theorem s8_221PackedNode25RangeB : (s8_221PackedNode25.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode25Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[25]! s8_221Cuts[25]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode25 6 = true
  decide +kernel
theorem s8_221PackedNode25Links : r78_scalarLinks s8_221Nodes 25 = true := by decide +kernel
theorem s8_221PackedNode25Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode25 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode25Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[25]!.vs.toFinset)
    (hs : s8_221Cuts[25]! < r78_cross s8_221Tab s8_221Nodes[25]!.vs.toFinset y) :
    y ∈ s8_221Nodes[25]!.ys ∨ y ∈ s8_221Nodes[25]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[25]!.vs.toFinset y at hs
  rw [s8_221PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode25.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode25 hr s8_221PackedNode25Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode25Guard ho hs

def s8_221PackedNode26 : ScalarNode := ⟨[1,7,56],[3],[],[(166,24),(28,25)]⟩
theorem s8_221PackedNode26Eq : s8_221Nodes[26]! = s8_221PackedNode26 := rfl
theorem s8_221PackedNode26Nodup : s8_221PackedNode26.vs.Nodup := by decide +kernel
theorem s8_221PackedNode26RangeB : (s8_221PackedNode26.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode26Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[26]! s8_221Cuts[26]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode26 4 = true
  decide +kernel
theorem s8_221PackedNode26Links : r78_scalarLinks s8_221Nodes 26 = true := by decide +kernel
theorem s8_221PackedNode26Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode26 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode26Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[26]!.vs.toFinset)
    (hs : s8_221Cuts[26]! < r78_cross s8_221Tab s8_221Nodes[26]!.vs.toFinset y) :
    y ∈ s8_221Nodes[26]!.ys ∨ y ∈ s8_221Nodes[26]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[26]!.vs.toFinset y at hs
  rw [s8_221PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode26.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode26 hr s8_221PackedNode26Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode26Guard ho hs

def s8_221PackedNode27 : ScalarNode := ⟨[1,7,64],[],[],[]⟩
theorem s8_221PackedNode27Eq : s8_221Nodes[27]! = s8_221PackedNode27 := rfl
theorem s8_221PackedNode27Nodup : s8_221PackedNode27.vs.Nodup := by decide +kernel
theorem s8_221PackedNode27RangeB : (s8_221PackedNode27.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode27Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[27]! s8_221Cuts[27]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode27 4 = true
  decide +kernel
theorem s8_221PackedNode27Links : r78_scalarLinks s8_221Nodes 27 = true := by decide +kernel
theorem s8_221PackedNode27Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode27 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode27Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[27]!.vs.toFinset)
    (hs : s8_221Cuts[27]! < r78_cross s8_221Tab s8_221Nodes[27]!.vs.toFinset y) :
    y ∈ s8_221Nodes[27]!.ys ∨ y ∈ s8_221Nodes[27]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[27]!.vs.toFinset y at hs
  rw [s8_221PackedNode27Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode27.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode27RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode27 hr s8_221PackedNode27Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode27Guard ho hs

end SunDistinctPowers.EightLocal.R78
