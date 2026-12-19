import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode44 : ScalarNode := ⟨[1,8,139],[4],[],[]⟩
theorem s8_221PackedNode44Eq : s8_221Nodes[44]! = s8_221PackedNode44 := rfl
theorem s8_221PackedNode44Nodup : s8_221PackedNode44.vs.Nodup := by decide +kernel
theorem s8_221PackedNode44RangeB : (s8_221PackedNode44.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode44Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[44]! s8_221Cuts[44]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode44 4 = true
  decide +kernel
theorem s8_221PackedNode44Links : r78_scalarLinks s8_221Nodes 44 = true := by decide +kernel
theorem s8_221PackedNode44Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode44 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode44Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[44]!.vs.toFinset)
    (hs : s8_221Cuts[44]! < r78_cross s8_221Tab s8_221Nodes[44]!.vs.toFinset y) :
    y ∈ s8_221Nodes[44]!.ys ∨ y ∈ s8_221Nodes[44]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[44]!.vs.toFinset y at hs
  rw [s8_221PackedNode44Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode44.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode44RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode44 hr s8_221PackedNode44Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode44Guard ho hs

def s8_221PackedNode45 : ScalarNode := ⟨[1,8,167],[2],[],[]⟩
theorem s8_221PackedNode45Eq : s8_221Nodes[45]! = s8_221PackedNode45 := rfl
theorem s8_221PackedNode45Nodup : s8_221PackedNode45.vs.Nodup := by decide +kernel
theorem s8_221PackedNode45RangeB : (s8_221PackedNode45.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode45Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[45]! s8_221Cuts[45]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode45 4 = true
  decide +kernel
theorem s8_221PackedNode45Links : r78_scalarLinks s8_221Nodes 45 = true := by decide +kernel
theorem s8_221PackedNode45Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode45 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode45Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[45]!.vs.toFinset)
    (hs : s8_221Cuts[45]! < r78_cross s8_221Tab s8_221Nodes[45]!.vs.toFinset y) :
    y ∈ s8_221Nodes[45]!.ys ∨ y ∈ s8_221Nodes[45]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[45]!.vs.toFinset y at hs
  rw [s8_221PackedNode45Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode45.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode45RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode45 hr s8_221PackedNode45Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode45Guard ho hs

def s8_221PackedNode46 : ScalarNode := ⟨[1,8,194],[4],[],[]⟩
theorem s8_221PackedNode46Eq : s8_221Nodes[46]! = s8_221PackedNode46 := rfl
theorem s8_221PackedNode46Nodup : s8_221PackedNode46.vs.Nodup := by decide +kernel
theorem s8_221PackedNode46RangeB : (s8_221PackedNode46.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode46Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[46]! s8_221Cuts[46]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode46 4 = true
  decide +kernel
theorem s8_221PackedNode46Links : r78_scalarLinks s8_221Nodes 46 = true := by decide +kernel
theorem s8_221PackedNode46Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode46 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode46Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[46]!.vs.toFinset)
    (hs : s8_221Cuts[46]! < r78_cross s8_221Tab s8_221Nodes[46]!.vs.toFinset y) :
    y ∈ s8_221Nodes[46]!.ys ∨ y ∈ s8_221Nodes[46]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[46]!.vs.toFinset y at hs
  rw [s8_221PackedNode46Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode46.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode46RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode46 hr s8_221PackedNode46Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode46Guard ho hs

def s8_221PackedNode47 : ScalarNode := ⟨[1,32,57],[],[],[]⟩
theorem s8_221PackedNode47Eq : s8_221Nodes[47]! = s8_221PackedNode47 := rfl
theorem s8_221PackedNode47Nodup : s8_221PackedNode47.vs.Nodup := by decide +kernel
theorem s8_221PackedNode47RangeB : (s8_221PackedNode47.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode47Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[47]! s8_221Cuts[47]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode47 4 = true
  decide +kernel
theorem s8_221PackedNode47Links : r78_scalarLinks s8_221Nodes 47 = true := by decide +kernel
theorem s8_221PackedNode47Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode47 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode47Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[47]!.vs.toFinset)
    (hs : s8_221Cuts[47]! < r78_cross s8_221Tab s8_221Nodes[47]!.vs.toFinset y) :
    y ∈ s8_221Nodes[47]!.ys ∨ y ∈ s8_221Nodes[47]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[47]!.vs.toFinset y at hs
  rw [s8_221PackedNode47Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode47.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode47RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode47 hr s8_221PackedNode47Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode47Guard ho hs

end SunDistinctPowers.EightLocal.R78
