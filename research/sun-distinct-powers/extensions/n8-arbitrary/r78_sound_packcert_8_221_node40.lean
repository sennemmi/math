import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode40 : ScalarNode := ⟨[1,8,57],[2],[],[]⟩
theorem s8_221PackedNode40Eq : s8_221Nodes[40]! = s8_221PackedNode40 := rfl
theorem s8_221PackedNode40Nodup : s8_221PackedNode40.vs.Nodup := by decide +kernel
theorem s8_221PackedNode40RangeB : (s8_221PackedNode40.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode40Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[40]! s8_221Cuts[40]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode40 4 = true
  decide +kernel
theorem s8_221PackedNode40Links : r78_scalarLinks s8_221Nodes 40 = true := by decide +kernel
theorem s8_221PackedNode40Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode40 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode40Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[40]!.vs.toFinset)
    (hs : s8_221Cuts[40]! < r78_cross s8_221Tab s8_221Nodes[40]!.vs.toFinset y) :
    y ∈ s8_221Nodes[40]!.ys ∨ y ∈ s8_221Nodes[40]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[40]!.vs.toFinset y at hs
  rw [s8_221PackedNode40Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode40.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode40RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode40 hr s8_221PackedNode40Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode40Guard ho hs

def s8_221PackedNode41 : ScalarNode := ⟨[1,8,64],[32,2],[],[]⟩
theorem s8_221PackedNode41Eq : s8_221Nodes[41]! = s8_221PackedNode41 := rfl
theorem s8_221PackedNode41Nodup : s8_221PackedNode41.vs.Nodup := by decide +kernel
theorem s8_221PackedNode41RangeB : (s8_221PackedNode41.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode41Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[41]! s8_221Cuts[41]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode41 4 = true
  decide +kernel
theorem s8_221PackedNode41Links : r78_scalarLinks s8_221Nodes 41 = true := by decide +kernel
theorem s8_221PackedNode41Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode41 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode41Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[41]!.vs.toFinset)
    (hs : s8_221Cuts[41]! < r78_cross s8_221Tab s8_221Nodes[41]!.vs.toFinset y) :
    y ∈ s8_221Nodes[41]!.ys ∨ y ∈ s8_221Nodes[41]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[41]!.vs.toFinset y at hs
  rw [s8_221PackedNode41Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode41.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode41RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode41 hr s8_221PackedNode41Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode41Guard ho hs

def s8_221PackedNode42 : ScalarNode := ⟨[1,8,95,158],[32,150,79,16],[],[]⟩
theorem s8_221PackedNode42Eq : s8_221Nodes[42]! = s8_221PackedNode42 := rfl
theorem s8_221PackedNode42Nodup : s8_221PackedNode42.vs.Nodup := by decide +kernel
theorem s8_221PackedNode42RangeB : (s8_221PackedNode42.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode42Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[42]! s8_221Cuts[42]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode42 5 = true
  decide +kernel
theorem s8_221PackedNode42Links : r78_scalarLinks s8_221Nodes 42 = true := by decide +kernel
theorem s8_221PackedNode42Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode42 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode42Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[42]!.vs.toFinset)
    (hs : s8_221Cuts[42]! < r78_cross s8_221Tab s8_221Nodes[42]!.vs.toFinset y) :
    y ∈ s8_221Nodes[42]!.ys ∨ y ∈ s8_221Nodes[42]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[42]!.vs.toFinset y at hs
  rw [s8_221PackedNode42Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode42.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode42RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode42 hr s8_221PackedNode42Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode42Guard ho hs

def s8_221PackedNode43 : ScalarNode := ⟨[1,8,95],[32,2],[],[(158,42)]⟩
theorem s8_221PackedNode43Eq : s8_221Nodes[43]! = s8_221PackedNode43 := rfl
theorem s8_221PackedNode43Nodup : s8_221PackedNode43.vs.Nodup := by decide +kernel
theorem s8_221PackedNode43RangeB : (s8_221PackedNode43.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode43Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[43]! s8_221Cuts[43]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode43 4 = true
  decide +kernel
theorem s8_221PackedNode43Links : r78_scalarLinks s8_221Nodes 43 = true := by decide +kernel
theorem s8_221PackedNode43Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode43 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode43Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[43]!.vs.toFinset)
    (hs : s8_221Cuts[43]! < r78_cross s8_221Tab s8_221Nodes[43]!.vs.toFinset y) :
    y ∈ s8_221Nodes[43]!.ys ∨ y ∈ s8_221Nodes[43]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[43]!.vs.toFinset y at hs
  rw [s8_221PackedNode43Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode43.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode43RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode43 hr s8_221PackedNode43Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode43Guard ho hs

end SunDistinctPowers.EightLocal.R78
