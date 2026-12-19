import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode60 : ScalarNode := ⟨[1,7,75,82],[109,21,14],[],[(41,56)]⟩
theorem s8_143PackedNode60Eq : s8_143Nodes[60]! = s8_143PackedNode60 := rfl
theorem s8_143PackedNode60Nodup : s8_143PackedNode60.vs.Nodup := by decide +kernel
theorem s8_143PackedNode60RangeB : (s8_143PackedNode60.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode60Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[60]! s8_143Cuts[60]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode60 5 = true
  decide +kernel
theorem s8_143PackedNode60Links : r78_scalarLinks s8_143Nodes 60 = true := by decide +kernel
theorem s8_143PackedNode60Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode60 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode60Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[60]!.vs.toFinset)
    (hs : s8_143Cuts[60]! < r78_cross s8_143Tab s8_143Nodes[60]!.vs.toFinset y) :
    y ∈ s8_143Nodes[60]!.ys ∨ y ∈ s8_143Nodes[60]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[60]!.vs.toFinset y at hs
  rw [s8_143PackedNode60Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode60.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode60RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode60 hr s8_143PackedNode60Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode60Guard ho hs

def s8_143PackedNode61 : ScalarNode := ⟨[1,7,82],[21],[],[(75,60),(41,57)]⟩
theorem s8_143PackedNode61Eq : s8_143Nodes[61]! = s8_143PackedNode61 := rfl
theorem s8_143PackedNode61Nodup : s8_143PackedNode61.vs.Nodup := by decide +kernel
theorem s8_143PackedNode61RangeB : (s8_143PackedNode61.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode61Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[61]! s8_143Cuts[61]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode61 4 = true
  decide +kernel
theorem s8_143PackedNode61Links : r78_scalarLinks s8_143Nodes 61 = true := by decide +kernel
theorem s8_143PackedNode61Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode61 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode61Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[61]!.vs.toFinset)
    (hs : s8_143Cuts[61]! < r78_cross s8_143Tab s8_143Nodes[61]!.vs.toFinset y) :
    y ∈ s8_143Nodes[61]!.ys ∨ y ∈ s8_143Nodes[61]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[61]!.vs.toFinset y at hs
  rw [s8_143PackedNode61Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode61.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode61RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode61 hr s8_143PackedNode61Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode61Guard ho hs

def s8_143PackedNode62 : ScalarNode := ⟨[1,7,90],[],[],[]⟩
theorem s8_143PackedNode62Eq : s8_143Nodes[62]! = s8_143PackedNode62 := rfl
theorem s8_143PackedNode62Nodup : s8_143PackedNode62.vs.Nodup := by decide +kernel
theorem s8_143PackedNode62RangeB : (s8_143PackedNode62.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode62Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[62]! s8_143Cuts[62]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode62 4 = true
  decide +kernel
theorem s8_143PackedNode62Links : r78_scalarLinks s8_143Nodes 62 = true := by decide +kernel
theorem s8_143PackedNode62Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode62 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode62Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[62]!.vs.toFinset)
    (hs : s8_143Cuts[62]! < r78_cross s8_143Tab s8_143Nodes[62]!.vs.toFinset y) :
    y ∈ s8_143Nodes[62]!.ys ∨ y ∈ s8_143Nodes[62]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[62]!.vs.toFinset y at hs
  rw [s8_143PackedNode62Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode62.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode62RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode62 hr s8_143PackedNode62Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode62Guard ho hs

def s8_143PackedNode63 : ScalarNode := ⟨[1,7,48,49,96],[2],[],[]⟩
theorem s8_143PackedNode63Eq : s8_143Nodes[63]! = s8_143PackedNode63 := rfl
theorem s8_143PackedNode63Nodup : s8_143PackedNode63.vs.Nodup := by decide +kernel
theorem s8_143PackedNode63RangeB : (s8_143PackedNode63.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode63Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[63]! s8_143Cuts[63]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode63 7 = true
  decide +kernel
theorem s8_143PackedNode63Links : r78_scalarLinks s8_143Nodes 63 = true := by decide +kernel
theorem s8_143PackedNode63Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode63 7 0 143 = true := by decide +kernel
theorem s8_143PackedNode63Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[63]!.vs.toFinset)
    (hs : s8_143Cuts[63]! < r78_cross s8_143Tab s8_143Nodes[63]!.vs.toFinset y) :
    y ∈ s8_143Nodes[63]!.ys ∨ y ∈ s8_143Nodes[63]!.children.map Prod.fst := by
  change y < 143 at hy
  change 7 < r78_cross s8_143Tab s8_143Nodes[63]!.vs.toFinset y at hs
  rw [s8_143PackedNode63Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode63.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode63RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode63 hr s8_143PackedNode63Nodup
      (P:=7) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode63Guard ho hs

end SunDistinctPowers.EightLocal.R78
