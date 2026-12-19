import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode28 : ScalarNode := ⟨[1,4,94,156],[],[],[(63,27)]⟩
theorem s8_187PackedNode28Eq : s8_187Nodes[28]! = s8_187PackedNode28 := rfl
theorem s8_187PackedNode28Nodup : s8_187PackedNode28.vs.Nodup := by decide +kernel
theorem s8_187PackedNode28RangeB : (s8_187PackedNode28.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode28Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[28]! s8_187Cuts[28]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode28 6 = true
  decide +kernel
theorem s8_187PackedNode28Links : r78_scalarLinks s8_187Nodes 28 = true := by decide +kernel
theorem s8_187PackedNode28Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode28 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode28Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[28]!.vs.toFinset)
    (hs : s8_187Cuts[28]! < r78_cross s8_187Tab s8_187Nodes[28]!.vs.toFinset y) :
    y ∈ s8_187Nodes[28]!.ys ∨ y ∈ s8_187Nodes[28]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[28]!.vs.toFinset y at hs
  rw [s8_187PackedNode28Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode28.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode28RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode28 hr s8_187PackedNode28Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode28Guard ho hs

def s8_187PackedNode29 : ScalarNode := ⟨[1,4,156],[63],[],[(126,24),(94,28)]⟩
theorem s8_187PackedNode29Eq : s8_187Nodes[29]! = s8_187PackedNode29 := rfl
theorem s8_187PackedNode29Nodup : s8_187PackedNode29.vs.Nodup := by decide +kernel
theorem s8_187PackedNode29RangeB : (s8_187PackedNode29.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode29Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[29]! s8_187Cuts[29]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode29 4 = true
  decide +kernel
theorem s8_187PackedNode29Links : r78_scalarLinks s8_187Nodes 29 = true := by decide +kernel
theorem s8_187PackedNode29Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode29 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode29Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[29]!.vs.toFinset)
    (hs : s8_187Cuts[29]! < r78_cross s8_187Tab s8_187Nodes[29]!.vs.toFinset y) :
    y ∈ s8_187Nodes[29]!.ys ∨ y ∈ s8_187Nodes[29]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[29]!.vs.toFinset y at hs
  rw [s8_187PackedNode29Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode29.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode29RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode29 hr s8_187PackedNode29Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode29Guard ho hs

def s8_187PackedNode30 : ScalarNode := ⟨[1,6,48,95],[2,141,3],[],[]⟩
theorem s8_187PackedNode30Eq : s8_187Nodes[30]! = s8_187PackedNode30 := rfl
theorem s8_187PackedNode30Nodup : s8_187PackedNode30.vs.Nodup := by decide +kernel
theorem s8_187PackedNode30RangeB : (s8_187PackedNode30.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode30Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[30]! s8_187Cuts[30]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode30 5 = true
  decide +kernel
theorem s8_187PackedNode30Links : r78_scalarLinks s8_187Nodes 30 = true := by decide +kernel
theorem s8_187PackedNode30Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode30 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode30Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[30]!.vs.toFinset)
    (hs : s8_187Cuts[30]! < r78_cross s8_187Tab s8_187Nodes[30]!.vs.toFinset y) :
    y ∈ s8_187Nodes[30]!.ys ∨ y ∈ s8_187Nodes[30]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[30]!.vs.toFinset y at hs
  rw [s8_187PackedNode30Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode30.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode30RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode30 hr s8_187PackedNode30Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode30Guard ho hs

def s8_187PackedNode31 : ScalarNode := ⟨[1,6,48],[24,2],[],[(95,30)]⟩
theorem s8_187PackedNode31Eq : s8_187Nodes[31]! = s8_187PackedNode31 := rfl
theorem s8_187PackedNode31Nodup : s8_187PackedNode31.vs.Nodup := by decide +kernel
theorem s8_187PackedNode31RangeB : (s8_187PackedNode31.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode31Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[31]! s8_187Cuts[31]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode31 4 = true
  decide +kernel
theorem s8_187PackedNode31Links : r78_scalarLinks s8_187Nodes 31 = true := by decide +kernel
theorem s8_187PackedNode31Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode31 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode31Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[31]!.vs.toFinset)
    (hs : s8_187Cuts[31]! < r78_cross s8_187Tab s8_187Nodes[31]!.vs.toFinset y) :
    y ∈ s8_187Nodes[31]!.ys ∨ y ∈ s8_187Nodes[31]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[31]!.vs.toFinset y at hs
  rw [s8_187PackedNode31Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode31.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode31RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode31 hr s8_187PackedNode31Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode31Guard ho hs

end SunDistinctPowers.EightLocal.R78
