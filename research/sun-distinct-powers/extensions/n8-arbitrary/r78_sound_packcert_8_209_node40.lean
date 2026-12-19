import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode40 : ScalarNode := ⟨[1,36,127],[],[],[]⟩
theorem s8_209PackedNode40Eq : s8_209Nodes[40]! = s8_209PackedNode40 := rfl
theorem s8_209PackedNode40Nodup : s8_209PackedNode40.vs.Nodup := by decide +kernel
theorem s8_209PackedNode40RangeB : (s8_209PackedNode40.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode40Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[40]! s8_209Cuts[40]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode40 4 = true
  decide +kernel
theorem s8_209PackedNode40Links : r78_scalarLinks s8_209Nodes 40 = true := by decide +kernel
theorem s8_209PackedNode40Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode40 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode40Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[40]!.vs.toFinset)
    (hs : s8_209Cuts[40]! < r78_cross s8_209Tab s8_209Nodes[40]!.vs.toFinset y) :
    y ∈ s8_209Nodes[40]!.ys ∨ y ∈ s8_209Nodes[40]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[40]!.vs.toFinset y at hs
  rw [s8_209PackedNode40Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode40.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode40RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode40 hr s8_209PackedNode40Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode40Guard ho hs

def s8_209PackedNode41 : ScalarNode := ⟨[1,43,72],[],[],[]⟩
theorem s8_209PackedNode41Eq : s8_209Nodes[41]! = s8_209PackedNode41 := rfl
theorem s8_209PackedNode41Nodup : s8_209PackedNode41.vs.Nodup := by decide +kernel
theorem s8_209PackedNode41RangeB : (s8_209PackedNode41.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode41Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[41]! s8_209Cuts[41]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode41 4 = true
  decide +kernel
theorem s8_209PackedNode41Links : r78_scalarLinks s8_209Nodes 41 = true := by decide +kernel
theorem s8_209PackedNode41Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode41 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode41Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[41]!.vs.toFinset)
    (hs : s8_209Cuts[41]! < r78_cross s8_209Tab s8_209Nodes[41]!.vs.toFinset y) :
    y ∈ s8_209Nodes[41]!.ys ∨ y ∈ s8_209Nodes[41]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[41]!.vs.toFinset y at hs
  rw [s8_209PackedNode41Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode41.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode41RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode41 hr s8_209PackedNode41Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode41Guard ho hs

def s8_209PackedNode42 : ScalarNode := ⟨[1,43,108],[],[],[]⟩
theorem s8_209PackedNode42Eq : s8_209Nodes[42]! = s8_209PackedNode42 := rfl
theorem s8_209PackedNode42Nodup : s8_209PackedNode42.vs.Nodup := by decide +kernel
theorem s8_209PackedNode42RangeB : (s8_209PackedNode42.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode42Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[42]! s8_209Cuts[42]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode42 4 = true
  decide +kernel
theorem s8_209PackedNode42Links : r78_scalarLinks s8_209Nodes 42 = true := by decide +kernel
theorem s8_209PackedNode42Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode42 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode42Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[42]!.vs.toFinset)
    (hs : s8_209Cuts[42]! < r78_cross s8_209Tab s8_209Nodes[42]!.vs.toFinset y) :
    y ∈ s8_209Nodes[42]!.ys ∨ y ∈ s8_209Nodes[42]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[42]!.vs.toFinset y at hs
  rw [s8_209PackedNode42Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode42.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode42RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode42 hr s8_209PackedNode42Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode42Guard ho hs

def s8_209PackedNode43 : ScalarNode := ⟨[1,54,90],[],[],[]⟩
theorem s8_209PackedNode43Eq : s8_209Nodes[43]! = s8_209PackedNode43 := rfl
theorem s8_209PackedNode43Nodup : s8_209PackedNode43.vs.Nodup := by decide +kernel
theorem s8_209PackedNode43RangeB : (s8_209PackedNode43.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode43Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[43]! s8_209Cuts[43]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode43 4 = true
  decide +kernel
theorem s8_209PackedNode43Links : r78_scalarLinks s8_209Nodes 43 = true := by decide +kernel
theorem s8_209PackedNode43Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode43 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode43Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[43]!.vs.toFinset)
    (hs : s8_209Cuts[43]! < r78_cross s8_209Tab s8_209Nodes[43]!.vs.toFinset y) :
    y ∈ s8_209Nodes[43]!.ys ∨ y ∈ s8_209Nodes[43]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[43]!.vs.toFinset y at hs
  rw [s8_209PackedNode43Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode43.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode43RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode43 hr s8_209PackedNode43Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode43Guard ho hs

end SunDistinctPowers.EightLocal.R78
