import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode44 : ScalarNode := ⟨[1,54,126],[],[],[]⟩
theorem s8_209PackedNode44Eq : s8_209Nodes[44]! = s8_209PackedNode44 := rfl
theorem s8_209PackedNode44Nodup : s8_209PackedNode44.vs.Nodup := by decide +kernel
theorem s8_209PackedNode44RangeB : (s8_209PackedNode44.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode44Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[44]! s8_209Cuts[44]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode44 4 = true
  decide +kernel
theorem s8_209PackedNode44Links : r78_scalarLinks s8_209Nodes 44 = true := by decide +kernel
theorem s8_209PackedNode44Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode44 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode44Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[44]!.vs.toFinset)
    (hs : s8_209Cuts[44]! < r78_cross s8_209Tab s8_209Nodes[44]!.vs.toFinset y) :
    y ∈ s8_209Nodes[44]!.ys ∨ y ∈ s8_209Nodes[44]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[44]!.vs.toFinset y at hs
  rw [s8_209PackedNode44Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode44.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode44RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode44 hr s8_209PackedNode44Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode44Guard ho hs

def s8_209PackedNode45 : ScalarNode := ⟨[1,60,127],[90,30],[],[]⟩
theorem s8_209PackedNode45Eq : s8_209Nodes[45]! = s8_209PackedNode45 := rfl
theorem s8_209PackedNode45Nodup : s8_209PackedNode45.vs.Nodup := by decide +kernel
theorem s8_209PackedNode45RangeB : (s8_209PackedNode45.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode45Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[45]! s8_209Cuts[45]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode45 4 = true
  decide +kernel
theorem s8_209PackedNode45Links : r78_scalarLinks s8_209Nodes 45 = true := by decide +kernel
theorem s8_209PackedNode45Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode45 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode45Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[45]!.vs.toFinset)
    (hs : s8_209Cuts[45]! < r78_cross s8_209Tab s8_209Nodes[45]!.vs.toFinset y) :
    y ∈ s8_209Nodes[45]!.ys ∨ y ∈ s8_209Nodes[45]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[45]!.vs.toFinset y at hs
  rw [s8_209PackedNode45Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode45.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode45RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode45 hr s8_209PackedNode45Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode45Guard ho hs

def s8_209PackedNode46 : ScalarNode := ⟨[1,60,142],[140,2],[],[]⟩
theorem s8_209PackedNode46Eq : s8_209Nodes[46]! = s8_209PackedNode46 := rfl
theorem s8_209PackedNode46Nodup : s8_209PackedNode46.vs.Nodup := by decide +kernel
theorem s8_209PackedNode46RangeB : (s8_209PackedNode46.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode46Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[46]! s8_209Cuts[46]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode46 4 = true
  decide +kernel
theorem s8_209PackedNode46Links : r78_scalarLinks s8_209Nodes 46 = true := by decide +kernel
theorem s8_209PackedNode46Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode46 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode46Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[46]!.vs.toFinset)
    (hs : s8_209Cuts[46]! < r78_cross s8_209Tab s8_209Nodes[46]!.vs.toFinset y) :
    y ∈ s8_209Nodes[46]!.ys ∨ y ∈ s8_209Nodes[46]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[46]!.vs.toFinset y at hs
  rw [s8_209PackedNode46Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode46.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode46RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode46 hr s8_209PackedNode46Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode46Guard ho hs

def s8_209PackedNode47 : ScalarNode := ⟨[1,72,90],[],[],[]⟩
theorem s8_209PackedNode47Eq : s8_209Nodes[47]! = s8_209PackedNode47 := rfl
theorem s8_209PackedNode47Nodup : s8_209PackedNode47.vs.Nodup := by decide +kernel
theorem s8_209PackedNode47RangeB : (s8_209PackedNode47.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode47Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[47]! s8_209Cuts[47]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode47 4 = true
  decide +kernel
theorem s8_209PackedNode47Links : r78_scalarLinks s8_209Nodes 47 = true := by decide +kernel
theorem s8_209PackedNode47Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode47 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode47Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[47]!.vs.toFinset)
    (hs : s8_209Cuts[47]! < r78_cross s8_209Tab s8_209Nodes[47]!.vs.toFinset y) :
    y ∈ s8_209Nodes[47]!.ys ∨ y ∈ s8_209Nodes[47]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[47]!.vs.toFinset y at hs
  rw [s8_209PackedNode47Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode47.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode47RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode47 hr s8_209PackedNode47Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode47Guard ho hs

end SunDistinctPowers.EightLocal.R78
