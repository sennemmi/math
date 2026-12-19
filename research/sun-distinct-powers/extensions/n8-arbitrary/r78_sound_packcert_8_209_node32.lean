import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode32 : ScalarNode := ⟨[1,8,158],[2],[],[]⟩
theorem s8_209PackedNode32Eq : s8_209Nodes[32]! = s8_209PackedNode32 := rfl
theorem s8_209PackedNode32Nodup : s8_209PackedNode32.vs.Nodup := by decide +kernel
theorem s8_209PackedNode32RangeB : (s8_209PackedNode32.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode32Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[32]! s8_209Cuts[32]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode32 4 = true
  decide +kernel
theorem s8_209PackedNode32Links : r78_scalarLinks s8_209Nodes 32 = true := by decide +kernel
theorem s8_209PackedNode32Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode32 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode32Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[32]!.vs.toFinset)
    (hs : s8_209Cuts[32]! < r78_cross s8_209Tab s8_209Nodes[32]!.vs.toFinset y) :
    y ∈ s8_209Nodes[32]!.ys ∨ y ∈ s8_209Nodes[32]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[32]!.vs.toFinset y at hs
  rw [s8_209PackedNode32Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode32.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode32RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode32 hr s8_209PackedNode32Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode32Guard ho hs

def s8_209PackedNode33 : ScalarNode := ⟨[1,8,180],[2],[],[]⟩
theorem s8_209PackedNode33Eq : s8_209Nodes[33]! = s8_209PackedNode33 := rfl
theorem s8_209PackedNode33Nodup : s8_209PackedNode33.vs.Nodup := by decide +kernel
theorem s8_209PackedNode33RangeB : (s8_209PackedNode33.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode33Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[33]! s8_209Cuts[33]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode33 4 = true
  decide +kernel
theorem s8_209PackedNode33Links : r78_scalarLinks s8_209Nodes 33 = true := by decide +kernel
theorem s8_209PackedNode33Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode33 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode33Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[33]!.vs.toFinset)
    (hs : s8_209Cuts[33]! < r78_cross s8_209Tab s8_209Nodes[33]!.vs.toFinset y) :
    y ∈ s8_209Nodes[33]!.ys ∨ y ∈ s8_209Nodes[33]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[33]!.vs.toFinset y at hs
  rw [s8_209PackedNode33Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode33.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode33RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode33 hr s8_209PackedNode33Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode33Guard ho hs

def s8_209PackedNode34 : ScalarNode := ⟨[1,27,43],[127,108,53,36],[],[]⟩
theorem s8_209PackedNode34Eq : s8_209Nodes[34]! = s8_209PackedNode34 := rfl
theorem s8_209PackedNode34Nodup : s8_209PackedNode34.vs.Nodup := by decide +kernel
theorem s8_209PackedNode34RangeB : (s8_209PackedNode34.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode34Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[34]! s8_209Cuts[34]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode34 3 = true
  decide +kernel
theorem s8_209PackedNode34Links : r78_scalarLinks s8_209Nodes 34 = true := by decide +kernel
theorem s8_209PackedNode34Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode34 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode34Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[34]!.vs.toFinset)
    (hs : s8_209Cuts[34]! < r78_cross s8_209Tab s8_209Nodes[34]!.vs.toFinset y) :
    y ∈ s8_209Nodes[34]!.ys ∨ y ∈ s8_209Nodes[34]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[34]!.vs.toFinset y at hs
  rw [s8_209PackedNode34Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode34.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode34RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode34 hr s8_209PackedNode34Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode34Guard ho hs

def s8_209PackedNode35 : ScalarNode := ⟨[1,27,127],[157,53,43,36],[],[]⟩
theorem s8_209PackedNode35Eq : s8_209Nodes[35]! = s8_209PackedNode35 := rfl
theorem s8_209PackedNode35Nodup : s8_209PackedNode35.vs.Nodup := by decide +kernel
theorem s8_209PackedNode35RangeB : (s8_209PackedNode35.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode35Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[35]! s8_209Cuts[35]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode35 3 = true
  decide +kernel
theorem s8_209PackedNode35Links : r78_scalarLinks s8_209Nodes 35 = true := by decide +kernel
theorem s8_209PackedNode35Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode35 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode35Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[35]!.vs.toFinset)
    (hs : s8_209Cuts[35]! < r78_cross s8_209Tab s8_209Nodes[35]!.vs.toFinset y) :
    y ∈ s8_209Nodes[35]!.ys ∨ y ∈ s8_209Nodes[35]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[35]!.vs.toFinset y at hs
  rw [s8_209PackedNode35Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode35.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode35RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode35 hr s8_209PackedNode35Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode35Guard ho hs

end SunDistinctPowers.EightLocal.R78
