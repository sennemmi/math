import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode52 : ScalarNode := ⟨[1,38,133],[],[],[]⟩
theorem s8_221PackedNode52Eq : s8_221Nodes[52]! = s8_221PackedNode52 := rfl
theorem s8_221PackedNode52Nodup : s8_221PackedNode52.vs.Nodup := by decide +kernel
theorem s8_221PackedNode52RangeB : (s8_221PackedNode52.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode52Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[52]! s8_221Cuts[52]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode52 4 = true
  decide +kernel
theorem s8_221PackedNode52Links : r78_scalarLinks s8_221Nodes 52 = true := by decide +kernel
theorem s8_221PackedNode52Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode52 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode52Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[52]!.vs.toFinset)
    (hs : s8_221Cuts[52]! < r78_cross s8_221Tab s8_221Nodes[52]!.vs.toFinset y) :
    y ∈ s8_221Nodes[52]!.ys ∨ y ∈ s8_221Nodes[52]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[52]!.vs.toFinset y at hs
  rw [s8_221PackedNode52Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode52.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode52RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode52 hr s8_221PackedNode52Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode52Guard ho hs

def s8_221PackedNode53 : ScalarNode := ⟨[1,57,89],[],[],[]⟩
theorem s8_221PackedNode53Eq : s8_221Nodes[53]! = s8_221PackedNode53 := rfl
theorem s8_221PackedNode53Nodup : s8_221PackedNode53.vs.Nodup := by decide +kernel
theorem s8_221PackedNode53RangeB : (s8_221PackedNode53.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode53Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[53]! s8_221Cuts[53]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode53 4 = true
  decide +kernel
theorem s8_221PackedNode53Links : r78_scalarLinks s8_221Nodes 53 = true := by decide +kernel
theorem s8_221PackedNode53Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode53 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode53Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[53]!.vs.toFinset)
    (hs : s8_221Cuts[53]! < r78_cross s8_221Tab s8_221Nodes[53]!.vs.toFinset y) :
    y ∈ s8_221Nodes[53]!.ys ∨ y ∈ s8_221Nodes[53]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[53]!.vs.toFinset y at hs
  rw [s8_221PackedNode53Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode53.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode53RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode53 hr s8_221PackedNode53Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode53Guard ho hs

def s8_221PackedNode54 : ScalarNode := ⟨[1,57,95],[],[],[]⟩
theorem s8_221PackedNode54Eq : s8_221Nodes[54]! = s8_221PackedNode54 := rfl
theorem s8_221PackedNode54Nodup : s8_221PackedNode54.vs.Nodup := by decide +kernel
theorem s8_221PackedNode54RangeB : (s8_221PackedNode54.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode54Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[54]! s8_221Cuts[54]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode54 4 = true
  decide +kernel
theorem s8_221PackedNode54Links : r78_scalarLinks s8_221Nodes 54 = true := by decide +kernel
theorem s8_221PackedNode54Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode54 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode54Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[54]!.vs.toFinset)
    (hs : s8_221Cuts[54]! < r78_cross s8_221Tab s8_221Nodes[54]!.vs.toFinset y) :
    y ∈ s8_221Nodes[54]!.ys ∨ y ∈ s8_221Nodes[54]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[54]!.vs.toFinset y at hs
  rw [s8_221PackedNode54Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode54.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode54RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode54 hr s8_221PackedNode54Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode54Guard ho hs

def s8_221PackedNode55 : ScalarNode := ⟨[1,95,114],[],[],[]⟩
theorem s8_221PackedNode55Eq : s8_221Nodes[55]! = s8_221PackedNode55 := rfl
theorem s8_221PackedNode55Nodup : s8_221PackedNode55.vs.Nodup := by decide +kernel
theorem s8_221PackedNode55RangeB : (s8_221PackedNode55.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode55Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[55]! s8_221Cuts[55]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode55 4 = true
  decide +kernel
theorem s8_221PackedNode55Links : r78_scalarLinks s8_221Nodes 55 = true := by decide +kernel
theorem s8_221PackedNode55Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode55 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode55Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[55]!.vs.toFinset)
    (hs : s8_221Cuts[55]! < r78_cross s8_221Tab s8_221Nodes[55]!.vs.toFinset y) :
    y ∈ s8_221Nodes[55]!.ys ∨ y ∈ s8_221Nodes[55]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[55]!.vs.toFinset y at hs
  rw [s8_221PackedNode55Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode55.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode55RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode55 hr s8_221PackedNode55Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode55Guard ho hs

end SunDistinctPowers.EightLocal.R78
