import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode28 : ScalarNode := ⟨[1,7,28,83,111,166],[56,14],[],[]⟩
theorem s8_221PackedNode28Eq : s8_221Nodes[28]! = s8_221PackedNode28 := rfl
theorem s8_221PackedNode28Nodup : s8_221PackedNode28.vs.Nodup := by decide +kernel
theorem s8_221PackedNode28RangeB : (s8_221PackedNode28.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode28Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[28]! s8_221Cuts[28]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode28 8 = true
  decide +kernel
theorem s8_221PackedNode28Links : r78_scalarLinks s8_221Nodes 28 = true := by decide +kernel
theorem s8_221PackedNode28Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode28 8 0 221 = true := by decide +kernel
theorem s8_221PackedNode28Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[28]!.vs.toFinset)
    (hs : s8_221Cuts[28]! < r78_cross s8_221Tab s8_221Nodes[28]!.vs.toFinset y) :
    y ∈ s8_221Nodes[28]!.ys ∨ y ∈ s8_221Nodes[28]!.children.map Prod.fst := by
  change y < 221 at hy
  change 8 < r78_cross s8_221Tab s8_221Nodes[28]!.vs.toFinset y at hs
  rw [s8_221PackedNode28Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode28.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode28RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode28 hr s8_221PackedNode28Nodup
      (P:=8) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode28Guard ho hs

def s8_221PackedNode29 : ScalarNode := ⟨[1,7,28,83,166],[56,14,152],[],[(111,28)]⟩
theorem s8_221PackedNode29Eq : s8_221Nodes[29]! = s8_221PackedNode29 := rfl
theorem s8_221PackedNode29Nodup : s8_221PackedNode29.vs.Nodup := by decide +kernel
theorem s8_221PackedNode29RangeB : (s8_221PackedNode29.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode29Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[29]! s8_221Cuts[29]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode29 6 = true
  decide +kernel
theorem s8_221PackedNode29Links : r78_scalarLinks s8_221Nodes 29 = true := by decide +kernel
theorem s8_221PackedNode29Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode29 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode29Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[29]!.vs.toFinset)
    (hs : s8_221Cuts[29]! < r78_cross s8_221Tab s8_221Nodes[29]!.vs.toFinset y) :
    y ∈ s8_221Nodes[29]!.ys ∨ y ∈ s8_221Nodes[29]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[29]!.vs.toFinset y at hs
  rw [s8_221PackedNode29Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode29.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode29RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode29 hr s8_221PackedNode29Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode29Guard ho hs

def s8_221PackedNode30 : ScalarNode := ⟨[1,7,83,166],[],[],[(28,29)]⟩
theorem s8_221PackedNode30Eq : s8_221Nodes[30]! = s8_221PackedNode30 := rfl
theorem s8_221PackedNode30Nodup : s8_221PackedNode30.vs.Nodup := by decide +kernel
theorem s8_221PackedNode30RangeB : (s8_221PackedNode30.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode30Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[30]! s8_221Cuts[30]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode30 6 = true
  decide +kernel
theorem s8_221PackedNode30Links : r78_scalarLinks s8_221Nodes 30 = true := by decide +kernel
theorem s8_221PackedNode30Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode30 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode30Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[30]!.vs.toFinset)
    (hs : s8_221Cuts[30]! < r78_cross s8_221Tab s8_221Nodes[30]!.vs.toFinset y) :
    y ∈ s8_221Nodes[30]!.ys ∨ y ∈ s8_221Nodes[30]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[30]!.vs.toFinset y at hs
  rw [s8_221PackedNode30Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode30.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode30RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode30 hr s8_221PackedNode30Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode30Guard ho hs

def s8_221PackedNode31 : ScalarNode := ⟨[1,7,76,83],[166,152,114],[],[]⟩
theorem s8_221PackedNode31Eq : s8_221Nodes[31]! = s8_221PackedNode31 := rfl
theorem s8_221PackedNode31Nodup : s8_221PackedNode31.vs.Nodup := by decide +kernel
theorem s8_221PackedNode31RangeB : (s8_221PackedNode31.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode31Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[31]! s8_221Cuts[31]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode31 5 = true
  decide +kernel
theorem s8_221PackedNode31Links : r78_scalarLinks s8_221Nodes 31 = true := by decide +kernel
theorem s8_221PackedNode31Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode31 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode31Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[31]!.vs.toFinset)
    (hs : s8_221Cuts[31]! < r78_cross s8_221Tab s8_221Nodes[31]!.vs.toFinset y) :
    y ∈ s8_221Nodes[31]!.ys ∨ y ∈ s8_221Nodes[31]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[31]!.vs.toFinset y at hs
  rw [s8_221PackedNode31Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode31.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode31RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode31 hr s8_221PackedNode31Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode31Guard ho hs

end SunDistinctPowers.EightLocal.R78
