import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode40 : ScalarNode := ⟨[1,5,30],[],[],[]⟩
theorem s8_143PackedNode40Eq : s8_143Nodes[40]! = s8_143PackedNode40 := rfl
theorem s8_143PackedNode40Nodup : s8_143PackedNode40.vs.Nodup := by decide +kernel
theorem s8_143PackedNode40RangeB : (s8_143PackedNode40.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode40Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[40]! s8_143Cuts[40]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode40 4 = true
  decide +kernel
theorem s8_143PackedNode40Links : r78_scalarLinks s8_143Nodes 40 = true := by decide +kernel
theorem s8_143PackedNode40Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode40 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode40Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[40]!.vs.toFinset)
    (hs : s8_143Cuts[40]! < r78_cross s8_143Tab s8_143Nodes[40]!.vs.toFinset y) :
    y ∈ s8_143Nodes[40]!.ys ∨ y ∈ s8_143Nodes[40]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[40]!.vs.toFinset y at hs
  rw [s8_143PackedNode40Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode40.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode40RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode40 hr s8_143PackedNode40Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode40Guard ho hs

def s8_143PackedNode41 : ScalarNode := ⟨[1,5,42],[],[],[]⟩
theorem s8_143PackedNode41Eq : s8_143Nodes[41]! = s8_143PackedNode41 := rfl
theorem s8_143PackedNode41Nodup : s8_143PackedNode41.vs.Nodup := by decide +kernel
theorem s8_143PackedNode41RangeB : (s8_143PackedNode41.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode41Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[41]! s8_143Cuts[41]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode41 4 = true
  decide +kernel
theorem s8_143PackedNode41Links : r78_scalarLinks s8_143Nodes 41 = true := by decide +kernel
theorem s8_143PackedNode41Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode41 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode41Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[41]!.vs.toFinset)
    (hs : s8_143Cuts[41]! < r78_cross s8_143Tab s8_143Nodes[41]!.vs.toFinset y) :
    y ∈ s8_143Nodes[41]!.ys ∨ y ∈ s8_143Nodes[41]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[41]!.vs.toFinset y at hs
  rw [s8_143PackedNode41Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode41.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode41RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode41 hr s8_143PackedNode41Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode41Guard ho hs

def s8_143PackedNode42 : ScalarNode := ⟨[1,5,58],[],[],[]⟩
theorem s8_143PackedNode42Eq : s8_143Nodes[42]! = s8_143PackedNode42 := rfl
theorem s8_143PackedNode42Nodup : s8_143PackedNode42.vs.Nodup := by decide +kernel
theorem s8_143PackedNode42RangeB : (s8_143PackedNode42.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode42Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[42]! s8_143Cuts[42]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode42 4 = true
  decide +kernel
theorem s8_143PackedNode42Links : r78_scalarLinks s8_143Nodes 42 = true := by decide +kernel
theorem s8_143PackedNode42Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode42 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode42Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[42]!.vs.toFinset)
    (hs : s8_143Cuts[42]! < r78_cross s8_143Tab s8_143Nodes[42]!.vs.toFinset y) :
    y ∈ s8_143Nodes[42]!.ys ∨ y ∈ s8_143Nodes[42]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[42]!.vs.toFinset y at hs
  rw [s8_143PackedNode42Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode42.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode42RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode42 hr s8_143PackedNode42Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode42Guard ho hs

def s8_143PackedNode43 : ScalarNode := ⟨[1,5,116],[],[],[]⟩
theorem s8_143PackedNode43Eq : s8_143Nodes[43]! = s8_143PackedNode43 := rfl
theorem s8_143PackedNode43Nodup : s8_143PackedNode43.vs.Nodup := by decide +kernel
theorem s8_143PackedNode43RangeB : (s8_143PackedNode43.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode43Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[43]! s8_143Cuts[43]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode43 4 = true
  decide +kernel
theorem s8_143PackedNode43Links : r78_scalarLinks s8_143Nodes 43 = true := by decide +kernel
theorem s8_143PackedNode43Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode43 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode43Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[43]!.vs.toFinset)
    (hs : s8_143Cuts[43]! < r78_cross s8_143Tab s8_143Nodes[43]!.vs.toFinset y) :
    y ∈ s8_143Nodes[43]!.ys ∨ y ∈ s8_143Nodes[43]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[43]!.vs.toFinset y at hs
  rw [s8_143PackedNode43Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode43.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode43RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode43 hr s8_143PackedNode43Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode43Guard ho hs

end SunDistinctPowers.EightLocal.R78
