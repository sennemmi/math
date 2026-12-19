import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode28 : ScalarNode := ⟨[1,4,6,8,12,24],[3],[],[]⟩
theorem s8_143PackedNode28Eq : s8_143Nodes[28]! = s8_143PackedNode28 := rfl
theorem s8_143PackedNode28Nodup : s8_143PackedNode28.vs.Nodup := by decide +kernel
theorem s8_143PackedNode28RangeB : (s8_143PackedNode28.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode28Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[28]! s8_143Cuts[28]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode28 9 = true
  decide +kernel
theorem s8_143PackedNode28Links : r78_scalarLinks s8_143Nodes 28 = true := by decide +kernel
theorem s8_143PackedNode28Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode28 9 0 143 = true := by decide +kernel
theorem s8_143PackedNode28Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[28]!.vs.toFinset)
    (hs : s8_143Cuts[28]! < r78_cross s8_143Tab s8_143Nodes[28]!.vs.toFinset y) :
    y ∈ s8_143Nodes[28]!.ys ∨ y ∈ s8_143Nodes[28]!.children.map Prod.fst := by
  change y < 143 at hy
  change 9 < r78_cross s8_143Tab s8_143Nodes[28]!.vs.toFinset y at hs
  rw [s8_143PackedNode28Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode28.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode28RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode28 hr s8_143PackedNode28Nodup
      (P:=9) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode28Guard ho hs

def s8_143PackedNode29 : ScalarNode := ⟨[1,4,6,8,24],[3,2,16],[],[(12,28)]⟩
theorem s8_143PackedNode29Eq : s8_143Nodes[29]! = s8_143PackedNode29 := rfl
theorem s8_143PackedNode29Nodup : s8_143PackedNode29.vs.Nodup := by decide +kernel
theorem s8_143PackedNode29RangeB : (s8_143PackedNode29.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode29Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[29]! s8_143Cuts[29]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode29 6 = true
  decide +kernel
theorem s8_143PackedNode29Links : r78_scalarLinks s8_143Nodes 29 = true := by decide +kernel
theorem s8_143PackedNode29Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode29 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode29Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[29]!.vs.toFinset)
    (hs : s8_143Cuts[29]! < r78_cross s8_143Tab s8_143Nodes[29]!.vs.toFinset y) :
    y ∈ s8_143Nodes[29]!.ys ∨ y ∈ s8_143Nodes[29]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[29]!.vs.toFinset y at hs
  rw [s8_143PackedNode29Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode29.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode29RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode29 hr s8_143PackedNode29Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode29Guard ho hs

def s8_143PackedNode30 : ScalarNode := ⟨[1,4,8,24],[],[],[(6,29)]⟩
theorem s8_143PackedNode30Eq : s8_143Nodes[30]! = s8_143PackedNode30 := rfl
theorem s8_143PackedNode30Nodup : s8_143PackedNode30.vs.Nodup := by decide +kernel
theorem s8_143PackedNode30RangeB : (s8_143PackedNode30.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode30Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[30]! s8_143Cuts[30]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode30 6 = true
  decide +kernel
theorem s8_143PackedNode30Links : r78_scalarLinks s8_143Nodes 30 = true := by decide +kernel
theorem s8_143PackedNode30Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode30 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode30Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[30]!.vs.toFinset)
    (hs : s8_143Cuts[30]! < r78_cross s8_143Tab s8_143Nodes[30]!.vs.toFinset y) :
    y ∈ s8_143Nodes[30]!.ys ∨ y ∈ s8_143Nodes[30]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[30]!.vs.toFinset y at hs
  rw [s8_143PackedNode30Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode30.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode30RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode30 hr s8_143PackedNode30Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode30Guard ho hs

def s8_143PackedNode31 : ScalarNode := ⟨[1,4,6,24],[3,12,2],[],[(8,29)]⟩
theorem s8_143PackedNode31Eq : s8_143Nodes[31]! = s8_143PackedNode31 := rfl
theorem s8_143PackedNode31Nodup : s8_143PackedNode31.vs.Nodup := by decide +kernel
theorem s8_143PackedNode31RangeB : (s8_143PackedNode31.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode31Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[31]! s8_143Cuts[31]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode31 5 = true
  decide +kernel
theorem s8_143PackedNode31Links : r78_scalarLinks s8_143Nodes 31 = true := by decide +kernel
theorem s8_143PackedNode31Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode31 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode31Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[31]!.vs.toFinset)
    (hs : s8_143Cuts[31]! < r78_cross s8_143Tab s8_143Nodes[31]!.vs.toFinset y) :
    y ∈ s8_143Nodes[31]!.ys ∨ y ∈ s8_143Nodes[31]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[31]!.vs.toFinset y at hs
  rw [s8_143PackedNode31Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode31.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode31RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode31 hr s8_143PackedNode31Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode31Guard ho hs

end SunDistinctPowers.EightLocal.R78
