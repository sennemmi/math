import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode24 : ScalarNode := ⟨[1,8,64],[2],[],[(190,19),(32,20),(3,23)]⟩
theorem s8_253PackedNode24Eq : s8_253Nodes[24]! = s8_253PackedNode24 := rfl
theorem s8_253PackedNode24Nodup : s8_253PackedNode24.vs.Nodup := by decide +kernel
theorem s8_253PackedNode24RangeB : (s8_253PackedNode24.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode24Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[24]! s8_253Cuts[24]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode24 4 = true
  decide +kernel
theorem s8_253PackedNode24Links : r78_scalarLinks s8_253Nodes 24 = true := by decide +kernel
theorem s8_253PackedNode24Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode24 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode24Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[24]!.vs.toFinset)
    (hs : s8_253Cuts[24]! < r78_cross s8_253Tab s8_253Nodes[24]!.vs.toFinset y) :
    y ∈ s8_253Nodes[24]!.ys ∨ y ∈ s8_253Nodes[24]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[24]!.vs.toFinset y at hs
  rw [s8_253PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode24.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode24 hr s8_253PackedNode24Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode24Guard ho hs

def s8_253PackedNode25 : ScalarNode := ⟨[1,8,212],[170,6,4,2],[],[]⟩
theorem s8_253PackedNode25Eq : s8_253Nodes[25]! = s8_253PackedNode25 := rfl
theorem s8_253PackedNode25Nodup : s8_253PackedNode25.vs.Nodup := by decide +kernel
theorem s8_253PackedNode25RangeB : (s8_253PackedNode25.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode25Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[25]! s8_253Cuts[25]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode25 3 = true
  decide +kernel
theorem s8_253PackedNode25Links : r78_scalarLinks s8_253Nodes 25 = true := by decide +kernel
theorem s8_253PackedNode25Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode25 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode25Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[25]!.vs.toFinset)
    (hs : s8_253Cuts[25]! < r78_cross s8_253Tab s8_253Nodes[25]!.vs.toFinset y) :
    y ∈ s8_253Nodes[25]!.ys ∨ y ∈ s8_253Nodes[25]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[25]!.vs.toFinset y at hs
  rw [s8_253PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode25.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode25 hr s8_253PackedNode25Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode25Guard ho hs

def s8_253PackedNode26 : ScalarNode := ⟨[1,32,86],[190,128,127,64],[],[]⟩
theorem s8_253PackedNode26Eq : s8_253Nodes[26]! = s8_253PackedNode26 := rfl
theorem s8_253PackedNode26Nodup : s8_253PackedNode26.vs.Nodup := by decide +kernel
theorem s8_253PackedNode26RangeB : (s8_253PackedNode26.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode26Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[26]! s8_253Cuts[26]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode26 3 = true
  decide +kernel
theorem s8_253PackedNode26Links : r78_scalarLinks s8_253Nodes 26 = true := by decide +kernel
theorem s8_253PackedNode26Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode26 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode26Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[26]!.vs.toFinset)
    (hs : s8_253Cuts[26]! < r78_cross s8_253Tab s8_253Nodes[26]!.vs.toFinset y) :
    y ∈ s8_253Nodes[26]!.ys ∨ y ∈ s8_253Nodes[26]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[26]!.vs.toFinset y at hs
  rw [s8_253PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode26.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode26 hr s8_253PackedNode26Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode26Guard ho hs

def s8_253PackedNode27 : ScalarNode := ⟨[1,32,171],[190,128,127,64],[],[]⟩
theorem s8_253PackedNode27Eq : s8_253Nodes[27]! = s8_253PackedNode27 := rfl
theorem s8_253PackedNode27Nodup : s8_253PackedNode27.vs.Nodup := by decide +kernel
theorem s8_253PackedNode27RangeB : (s8_253PackedNode27.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode27Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[27]! s8_253Cuts[27]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode27 3 = true
  decide +kernel
theorem s8_253PackedNode27Links : r78_scalarLinks s8_253Nodes 27 = true := by decide +kernel
theorem s8_253PackedNode27Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode27 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode27Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[27]!.vs.toFinset)
    (hs : s8_253Cuts[27]! < r78_cross s8_253Tab s8_253Nodes[27]!.vs.toFinset y) :
    y ∈ s8_253Nodes[27]!.ys ∨ y ∈ s8_253Nodes[27]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[27]!.vs.toFinset y at hs
  rw [s8_253PackedNode27Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode27.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode27RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode27 hr s8_253PackedNode27Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode27Guard ho hs

end SunDistinctPowers.EightLocal.R78
