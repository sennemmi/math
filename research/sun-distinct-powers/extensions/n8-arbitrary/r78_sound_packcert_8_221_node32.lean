import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode32 : ScalarNode := ⟨[1,7,83],[28],[],[(166,30),(76,31)]⟩
theorem s8_221PackedNode32Eq : s8_221Nodes[32]! = s8_221PackedNode32 := rfl
theorem s8_221PackedNode32Nodup : s8_221PackedNode32.vs.Nodup := by decide +kernel
theorem s8_221PackedNode32RangeB : (s8_221PackedNode32.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode32Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[32]! s8_221Cuts[32]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode32 4 = true
  decide +kernel
theorem s8_221PackedNode32Links : r78_scalarLinks s8_221Nodes 32 = true := by decide +kernel
theorem s8_221PackedNode32Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode32 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode32Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[32]!.vs.toFinset)
    (hs : s8_221Cuts[32]! < r78_cross s8_221Tab s8_221Nodes[32]!.vs.toFinset y) :
    y ∈ s8_221Nodes[32]!.ys ∨ y ∈ s8_221Nodes[32]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[32]!.vs.toFinset y at hs
  rw [s8_221PackedNode32Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode32.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode32RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode32 hr s8_221PackedNode32Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode32Guard ho hs

def s8_221PackedNode33 : ScalarNode := ⟨[1,7,89],[],[],[]⟩
theorem s8_221PackedNode33Eq : s8_221Nodes[33]! = s8_221PackedNode33 := rfl
theorem s8_221PackedNode33Nodup : s8_221PackedNode33.vs.Nodup := by decide +kernel
theorem s8_221PackedNode33RangeB : (s8_221PackedNode33.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode33Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[33]! s8_221Cuts[33]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode33 4 = true
  decide +kernel
theorem s8_221PackedNode33Links : r78_scalarLinks s8_221Nodes 33 = true := by decide +kernel
theorem s8_221PackedNode33Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode33 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode33Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[33]!.vs.toFinset)
    (hs : s8_221Cuts[33]! < r78_cross s8_221Tab s8_221Nodes[33]!.vs.toFinset y) :
    y ∈ s8_221Nodes[33]!.ys ∨ y ∈ s8_221Nodes[33]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[33]!.vs.toFinset y at hs
  rw [s8_221PackedNode33Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode33.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode33RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode33 hr s8_221PackedNode33Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode33Guard ho hs

def s8_221PackedNode34 : ScalarNode := ⟨[1,7,90],[],[],[]⟩
theorem s8_221PackedNode34Eq : s8_221Nodes[34]! = s8_221PackedNode34 := rfl
theorem s8_221PackedNode34Nodup : s8_221PackedNode34.vs.Nodup := by decide +kernel
theorem s8_221PackedNode34RangeB : (s8_221PackedNode34.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode34Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[34]! s8_221Cuts[34]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode34 4 = true
  decide +kernel
theorem s8_221PackedNode34Links : r78_scalarLinks s8_221Nodes 34 = true := by decide +kernel
theorem s8_221PackedNode34Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode34 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode34Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[34]!.vs.toFinset)
    (hs : s8_221Cuts[34]! < r78_cross s8_221Tab s8_221Nodes[34]!.vs.toFinset y) :
    y ∈ s8_221Nodes[34]!.ys ∨ y ∈ s8_221Nodes[34]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[34]!.vs.toFinset y at hs
  rw [s8_221PackedNode34Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode34.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode34RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode34 hr s8_221PackedNode34Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode34Guard ho hs

def s8_221PackedNode35 : ScalarNode := ⟨[1,7,159],[],[],[]⟩
theorem s8_221PackedNode35Eq : s8_221Nodes[35]! = s8_221PackedNode35 := rfl
theorem s8_221PackedNode35Nodup : s8_221PackedNode35.vs.Nodup := by decide +kernel
theorem s8_221PackedNode35RangeB : (s8_221PackedNode35.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode35Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[35]! s8_221Cuts[35]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode35 4 = true
  decide +kernel
theorem s8_221PackedNode35Links : r78_scalarLinks s8_221Nodes 35 = true := by decide +kernel
theorem s8_221PackedNode35Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode35 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode35Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[35]!.vs.toFinset)
    (hs : s8_221Cuts[35]! < r78_cross s8_221Tab s8_221Nodes[35]!.vs.toFinset y) :
    y ∈ s8_221Nodes[35]!.ys ∨ y ∈ s8_221Nodes[35]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[35]!.vs.toFinset y at hs
  rw [s8_221PackedNode35Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode35.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode35RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode35 hr s8_221PackedNode35Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode35Guard ho hs

end SunDistinctPowers.EightLocal.R78
