import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode32 : ScalarNode := ⟨[1,6,47,117],[141,94],[],[]⟩
theorem s8_187PackedNode32Eq : s8_187Nodes[32]! = s8_187PackedNode32 := rfl
theorem s8_187PackedNode32Nodup : s8_187PackedNode32.vs.Nodup := by decide +kernel
theorem s8_187PackedNode32RangeB : (s8_187PackedNode32.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode32Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[32]! s8_187Cuts[32]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode32 5 = true
  decide +kernel
theorem s8_187PackedNode32Links : r78_scalarLinks s8_187Nodes 32 = true := by decide +kernel
theorem s8_187PackedNode32Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode32 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode32Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[32]!.vs.toFinset)
    (hs : s8_187Cuts[32]! < r78_cross s8_187Tab s8_187Nodes[32]!.vs.toFinset y) :
    y ∈ s8_187Nodes[32]!.ys ∨ y ∈ s8_187Nodes[32]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[32]!.vs.toFinset y at hs
  rw [s8_187PackedNode32Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode32.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode32RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode32 hr s8_187PackedNode32Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode32Guard ho hs

def s8_187PackedNode33 : ScalarNode := ⟨[1,6,117],[4,3],[],[(47,32)]⟩
theorem s8_187PackedNode33Eq : s8_187Nodes[33]! = s8_187PackedNode33 := rfl
theorem s8_187PackedNode33Nodup : s8_187PackedNode33.vs.Nodup := by decide +kernel
theorem s8_187PackedNode33RangeB : (s8_187PackedNode33.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode33Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[33]! s8_187Cuts[33]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode33 4 = true
  decide +kernel
theorem s8_187PackedNode33Links : r78_scalarLinks s8_187Nodes 33 = true := by decide +kernel
theorem s8_187PackedNode33Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode33 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode33Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[33]!.vs.toFinset)
    (hs : s8_187Cuts[33]! < r78_cross s8_187Tab s8_187Nodes[33]!.vs.toFinset y) :
    y ∈ s8_187Nodes[33]!.ys ∨ y ∈ s8_187Nodes[33]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[33]!.vs.toFinset y at hs
  rw [s8_187PackedNode33Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode33.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode33RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode33 hr s8_187PackedNode33Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode33Guard ho hs

def s8_187PackedNode34 : ScalarNode := ⟨[1,7,81],[134],[],[]⟩
theorem s8_187PackedNode34Eq : s8_187Nodes[34]! = s8_187PackedNode34 := rfl
theorem s8_187PackedNode34Nodup : s8_187PackedNode34.vs.Nodup := by decide +kernel
theorem s8_187PackedNode34RangeB : (s8_187PackedNode34.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode34Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[34]! s8_187Cuts[34]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode34 4 = true
  decide +kernel
theorem s8_187PackedNode34Links : r78_scalarLinks s8_187Nodes 34 = true := by decide +kernel
theorem s8_187PackedNode34Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode34 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode34Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[34]!.vs.toFinset)
    (hs : s8_187Cuts[34]! < r78_cross s8_187Tab s8_187Nodes[34]!.vs.toFinset y) :
    y ∈ s8_187Nodes[34]!.ys ∨ y ∈ s8_187Nodes[34]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[34]!.vs.toFinset y at hs
  rw [s8_187PackedNode34Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode34.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode34RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode34 hr s8_187PackedNode34Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode34Guard ho hs

def s8_187PackedNode35 : ScalarNode := ⟨[1,7,134],[127],[],[]⟩
theorem s8_187PackedNode35Eq : s8_187Nodes[35]! = s8_187PackedNode35 := rfl
theorem s8_187PackedNode35Nodup : s8_187PackedNode35.vs.Nodup := by decide +kernel
theorem s8_187PackedNode35RangeB : (s8_187PackedNode35.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode35Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[35]! s8_187Cuts[35]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode35 4 = true
  decide +kernel
theorem s8_187PackedNode35Links : r78_scalarLinks s8_187Nodes 35 = true := by decide +kernel
theorem s8_187PackedNode35Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode35 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode35Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[35]!.vs.toFinset)
    (hs : s8_187Cuts[35]! < r78_cross s8_187Tab s8_187Nodes[35]!.vs.toFinset y) :
    y ∈ s8_187Nodes[35]!.ys ∨ y ∈ s8_187Nodes[35]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[35]!.vs.toFinset y at hs
  rw [s8_187PackedNode35Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode35.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode35RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode35 hr s8_187PackedNode35Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode35Guard ho hs

end SunDistinctPowers.EightLocal.R78
