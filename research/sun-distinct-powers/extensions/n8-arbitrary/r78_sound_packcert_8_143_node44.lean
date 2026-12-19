import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode44 : ScalarNode := ⟨[1,4,6,21],[3,2],[],[]⟩
theorem s8_143PackedNode44Eq : s8_143Nodes[44]! = s8_143PackedNode44 := rfl
theorem s8_143PackedNode44Nodup : s8_143PackedNode44.vs.Nodup := by decide +kernel
theorem s8_143PackedNode44RangeB : (s8_143PackedNode44.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode44Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[44]! s8_143Cuts[44]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode44 5 = true
  decide +kernel
theorem s8_143PackedNode44Links : r78_scalarLinks s8_143Nodes 44 = true := by decide +kernel
theorem s8_143PackedNode44Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode44 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode44Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[44]!.vs.toFinset)
    (hs : s8_143Cuts[44]! < r78_cross s8_143Tab s8_143Nodes[44]!.vs.toFinset y) :
    y ∈ s8_143Nodes[44]!.ys ∨ y ∈ s8_143Nodes[44]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[44]!.vs.toFinset y at hs
  rw [s8_143PackedNode44Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode44.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode44RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode44 hr s8_143PackedNode44Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode44Guard ho hs

def s8_143PackedNode45 : ScalarNode := ⟨[1,6,21],[3,2],[],[(4,44)]⟩
theorem s8_143PackedNode45Eq : s8_143Nodes[45]! = s8_143PackedNode45 := rfl
theorem s8_143PackedNode45Nodup : s8_143PackedNode45.vs.Nodup := by decide +kernel
theorem s8_143PackedNode45RangeB : (s8_143PackedNode45.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode45Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[45]! s8_143Cuts[45]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode45 4 = true
  decide +kernel
theorem s8_143PackedNode45Links : r78_scalarLinks s8_143Nodes 45 = true := by decide +kernel
theorem s8_143PackedNode45Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode45 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode45Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[45]!.vs.toFinset)
    (hs : s8_143Cuts[45]! < r78_cross s8_143Tab s8_143Nodes[45]!.vs.toFinset y) :
    y ∈ s8_143Nodes[45]!.ys ∨ y ∈ s8_143Nodes[45]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[45]!.vs.toFinset y at hs
  rw [s8_143PackedNode45Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode45.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode45RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode45 hr s8_143PackedNode45Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode45Guard ho hs

def s8_143PackedNode46 : ScalarNode := ⟨[1,6,37],[73,2],[],[]⟩
theorem s8_143PackedNode46Eq : s8_143Nodes[46]! = s8_143PackedNode46 := rfl
theorem s8_143PackedNode46Nodup : s8_143PackedNode46.vs.Nodup := by decide +kernel
theorem s8_143PackedNode46RangeB : (s8_143PackedNode46.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode46Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[46]! s8_143Cuts[46]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode46 4 = true
  decide +kernel
theorem s8_143PackedNode46Links : r78_scalarLinks s8_143Nodes 46 = true := by decide +kernel
theorem s8_143PackedNode46Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode46 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode46Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[46]!.vs.toFinset)
    (hs : s8_143Cuts[46]! < r78_cross s8_143Tab s8_143Nodes[46]!.vs.toFinset y) :
    y ∈ s8_143Nodes[46]!.ys ∨ y ∈ s8_143Nodes[46]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[46]!.vs.toFinset y at hs
  rw [s8_143PackedNode46Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode46.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode46RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode46 hr s8_143PackedNode46Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode46Guard ho hs

def s8_143PackedNode47 : ScalarNode := ⟨[1,6,41],[73,3],[],[]⟩
theorem s8_143PackedNode47Eq : s8_143Nodes[47]! = s8_143PackedNode47 := rfl
theorem s8_143PackedNode47Nodup : s8_143PackedNode47.vs.Nodup := by decide +kernel
theorem s8_143PackedNode47RangeB : (s8_143PackedNode47.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode47Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[47]! s8_143Cuts[47]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode47 4 = true
  decide +kernel
theorem s8_143PackedNode47Links : r78_scalarLinks s8_143Nodes 47 = true := by decide +kernel
theorem s8_143PackedNode47Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode47 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode47Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[47]!.vs.toFinset)
    (hs : s8_143Cuts[47]! < r78_cross s8_143Tab s8_143Nodes[47]!.vs.toFinset y) :
    y ∈ s8_143Nodes[47]!.ys ∨ y ∈ s8_143Nodes[47]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[47]!.vs.toFinset y at hs
  rw [s8_143PackedNode47Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode47.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode47RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode47 hr s8_143PackedNode47Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode47Guard ho hs

end SunDistinctPowers.EightLocal.R78
