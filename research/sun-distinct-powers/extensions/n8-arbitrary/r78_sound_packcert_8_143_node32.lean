import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode32 : ScalarNode := ⟨[1,4,24],[3],[],[(96,24),(72,25),(49,27),(8,30),(6,31)]⟩
theorem s8_143PackedNode32Eq : s8_143Nodes[32]! = s8_143PackedNode32 := rfl
theorem s8_143PackedNode32Nodup : s8_143PackedNode32.vs.Nodup := by decide +kernel
theorem s8_143PackedNode32RangeB : (s8_143PackedNode32.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode32Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[32]! s8_143Cuts[32]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode32 4 = true
  decide +kernel
theorem s8_143PackedNode32Links : r78_scalarLinks s8_143Nodes 32 = true := by decide +kernel
theorem s8_143PackedNode32Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode32 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode32Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[32]!.vs.toFinset)
    (hs : s8_143Cuts[32]! < r78_cross s8_143Tab s8_143Nodes[32]!.vs.toFinset y) :
    y ∈ s8_143Nodes[32]!.ys ∨ y ∈ s8_143Nodes[32]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[32]!.vs.toFinset y at hs
  rw [s8_143PackedNode32Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode32.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode32RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode32 hr s8_143PackedNode32Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode32Guard ho hs

def s8_143PackedNode33 : ScalarNode := ⟨[1,4,25],[49],[],[]⟩
theorem s8_143PackedNode33Eq : s8_143Nodes[33]! = s8_143PackedNode33 := rfl
theorem s8_143PackedNode33Nodup : s8_143PackedNode33.vs.Nodup := by decide +kernel
theorem s8_143PackedNode33RangeB : (s8_143PackedNode33.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode33Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[33]! s8_143Cuts[33]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode33 4 = true
  decide +kernel
theorem s8_143PackedNode33Links : r78_scalarLinks s8_143Nodes 33 = true := by decide +kernel
theorem s8_143PackedNode33Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode33 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode33Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[33]!.vs.toFinset)
    (hs : s8_143Cuts[33]! < r78_cross s8_143Tab s8_143Nodes[33]!.vs.toFinset y) :
    y ∈ s8_143Nodes[33]!.ys ∨ y ∈ s8_143Nodes[33]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[33]!.vs.toFinset y at hs
  rw [s8_143PackedNode33Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode33.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode33RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode33 hr s8_143PackedNode33Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode33Guard ho hs

def s8_143PackedNode34 : ScalarNode := ⟨[1,4,62],[3],[],[]⟩
theorem s8_143PackedNode34Eq : s8_143Nodes[34]! = s8_143PackedNode34 := rfl
theorem s8_143PackedNode34Nodup : s8_143PackedNode34.vs.Nodup := by decide +kernel
theorem s8_143PackedNode34RangeB : (s8_143PackedNode34.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode34Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[34]! s8_143Cuts[34]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode34 4 = true
  decide +kernel
theorem s8_143PackedNode34Links : r78_scalarLinks s8_143Nodes 34 = true := by decide +kernel
theorem s8_143PackedNode34Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode34 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode34Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[34]!.vs.toFinset)
    (hs : s8_143Cuts[34]! < r78_cross s8_143Tab s8_143Nodes[34]!.vs.toFinset y) :
    y ∈ s8_143Nodes[34]!.ys ∨ y ∈ s8_143Nodes[34]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[34]!.vs.toFinset y at hs
  rw [s8_143PackedNode34Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode34.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode34RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode34 hr s8_143PackedNode34Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode34Guard ho hs

def s8_143PackedNode35 : ScalarNode := ⟨[1,4,120],[49],[],[]⟩
theorem s8_143PackedNode35Eq : s8_143Nodes[35]! = s8_143PackedNode35 := rfl
theorem s8_143PackedNode35Nodup : s8_143PackedNode35.vs.Nodup := by decide +kernel
theorem s8_143PackedNode35RangeB : (s8_143PackedNode35.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode35Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[35]! s8_143Cuts[35]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode35 4 = true
  decide +kernel
theorem s8_143PackedNode35Links : r78_scalarLinks s8_143Nodes 35 = true := by decide +kernel
theorem s8_143PackedNode35Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode35 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode35Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[35]!.vs.toFinset)
    (hs : s8_143Cuts[35]! < r78_cross s8_143Tab s8_143Nodes[35]!.vs.toFinset y) :
    y ∈ s8_143Nodes[35]!.ys ∨ y ∈ s8_143Nodes[35]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[35]!.vs.toFinset y at hs
  rw [s8_143PackedNode35Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode35.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode35RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode35 hr s8_143PackedNode35Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode35Guard ho hs

end SunDistinctPowers.EightLocal.R78
