import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode28 : ScalarNode := ⟨[1,4,8,75,142,150],[71],[],[]⟩
theorem s8_209PackedNode28Eq : s8_209Nodes[28]! = s8_209PackedNode28 := rfl
theorem s8_209PackedNode28Nodup : s8_209PackedNode28.vs.Nodup := by decide +kernel
theorem s8_209PackedNode28RangeB : (s8_209PackedNode28.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode28Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[28]! s8_209Cuts[28]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode28 9 = true
  decide +kernel
theorem s8_209PackedNode28Links : r78_scalarLinks s8_209Nodes 28 = true := by decide +kernel
theorem s8_209PackedNode28Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode28 9 0 209 = true := by decide +kernel
theorem s8_209PackedNode28Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[28]!.vs.toFinset)
    (hs : s8_209Cuts[28]! < r78_cross s8_209Tab s8_209Nodes[28]!.vs.toFinset y) :
    y ∈ s8_209Nodes[28]!.ys ∨ y ∈ s8_209Nodes[28]!.children.map Prod.fst := by
  change y < 209 at hy
  change 9 < r78_cross s8_209Tab s8_209Nodes[28]!.vs.toFinset y at hs
  rw [s8_209PackedNode28Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode28.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode28RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode28 hr s8_209PackedNode28Nodup
      (P:=9) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode28Guard ho hs

def s8_209PackedNode29 : ScalarNode := ⟨[1,4,8,142,150],[71,2,16],[],[(75,28)]⟩
theorem s8_209PackedNode29Eq : s8_209Nodes[29]! = s8_209PackedNode29 := rfl
theorem s8_209PackedNode29Nodup : s8_209PackedNode29.vs.Nodup := by decide +kernel
theorem s8_209PackedNode29RangeB : (s8_209PackedNode29.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode29Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[29]! s8_209Cuts[29]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode29 5 = true
  decide +kernel
theorem s8_209PackedNode29Links : r78_scalarLinks s8_209Nodes 29 = true := by decide +kernel
theorem s8_209PackedNode29Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode29 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode29Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[29]!.vs.toFinset)
    (hs : s8_209Cuts[29]! < r78_cross s8_209Tab s8_209Nodes[29]!.vs.toFinset y) :
    y ∈ s8_209Nodes[29]!.ys ∨ y ∈ s8_209Nodes[29]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[29]!.vs.toFinset y at hs
  rw [s8_209PackedNode29Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode29.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode29RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode29 hr s8_209PackedNode29Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode29Guard ho hs

def s8_209PackedNode30 : ScalarNode := ⟨[1,8,142,150],[75,71,2,16],[],[(4,29)]⟩
theorem s8_209PackedNode30Eq : s8_209Nodes[30]! = s8_209PackedNode30 := rfl
theorem s8_209PackedNode30Nodup : s8_209PackedNode30.vs.Nodup := by decide +kernel
theorem s8_209PackedNode30RangeB : (s8_209PackedNode30.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode30Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[30]! s8_209Cuts[30]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode30 4 = true
  decide +kernel
theorem s8_209PackedNode30Links : r78_scalarLinks s8_209Nodes 30 = true := by decide +kernel
theorem s8_209PackedNode30Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode30 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode30Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[30]!.vs.toFinset)
    (hs : s8_209Cuts[30]! < r78_cross s8_209Tab s8_209Nodes[30]!.vs.toFinset y) :
    y ∈ s8_209Nodes[30]!.ys ∨ y ∈ s8_209Nodes[30]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[30]!.vs.toFinset y at hs
  rw [s8_209PackedNode30Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode30.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode30RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode30 hr s8_209PackedNode30Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode30Guard ho hs

def s8_209PackedNode31 : ScalarNode := ⟨[1,8,150],[4],[],[(142,30)]⟩
theorem s8_209PackedNode31Eq : s8_209Nodes[31]! = s8_209PackedNode31 := rfl
theorem s8_209PackedNode31Nodup : s8_209PackedNode31.vs.Nodup := by decide +kernel
theorem s8_209PackedNode31RangeB : (s8_209PackedNode31.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode31Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[31]! s8_209Cuts[31]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode31 4 = true
  decide +kernel
theorem s8_209PackedNode31Links : r78_scalarLinks s8_209Nodes 31 = true := by decide +kernel
theorem s8_209PackedNode31Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode31 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode31Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[31]!.vs.toFinset)
    (hs : s8_209Cuts[31]! < r78_cross s8_209Tab s8_209Nodes[31]!.vs.toFinset y) :
    y ∈ s8_209Nodes[31]!.ys ∨ y ∈ s8_209Nodes[31]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[31]!.vs.toFinset y at hs
  rw [s8_209PackedNode31Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode31.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode31RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode31 hr s8_209PackedNode31Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode31Guard ho hs

end SunDistinctPowers.EightLocal.R78
