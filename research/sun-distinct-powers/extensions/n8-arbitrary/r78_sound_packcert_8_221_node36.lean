import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode36 : ScalarNode := ⟨[1,7,178],[],[],[]⟩
theorem s8_221PackedNode36Eq : s8_221Nodes[36]! = s8_221PackedNode36 := rfl
theorem s8_221PackedNode36Nodup : s8_221PackedNode36.vs.Nodup := by decide +kernel
theorem s8_221PackedNode36RangeB : (s8_221PackedNode36.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode36Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[36]! s8_221Cuts[36]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode36 4 = true
  decide +kernel
theorem s8_221PackedNode36Links : r78_scalarLinks s8_221Nodes 36 = true := by decide +kernel
theorem s8_221PackedNode36Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode36 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode36Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[36]!.vs.toFinset)
    (hs : s8_221Cuts[36]! < r78_cross s8_221Tab s8_221Nodes[36]!.vs.toFinset y) :
    y ∈ s8_221Nodes[36]!.ys ∨ y ∈ s8_221Nodes[36]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[36]!.vs.toFinset y at hs
  rw [s8_221PackedNode36Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode36.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode36RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode36 hr s8_221PackedNode36Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode36Guard ho hs

def s8_221PackedNode37 : ScalarNode := ⟨[1,7,190],[],[],[]⟩
theorem s8_221PackedNode37Eq : s8_221Nodes[37]! = s8_221PackedNode37 := rfl
theorem s8_221PackedNode37Nodup : s8_221PackedNode37.vs.Nodup := by decide +kernel
theorem s8_221PackedNode37RangeB : (s8_221PackedNode37.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode37Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[37]! s8_221Cuts[37]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode37 4 = true
  decide +kernel
theorem s8_221PackedNode37Links : r78_scalarLinks s8_221Nodes 37 = true := by decide +kernel
theorem s8_221PackedNode37Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode37 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode37Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[37]!.vs.toFinset)
    (hs : s8_221Cuts[37]! < r78_cross s8_221Tab s8_221Nodes[37]!.vs.toFinset y) :
    y ∈ s8_221Nodes[37]!.ys ∨ y ∈ s8_221Nodes[37]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[37]!.vs.toFinset y at hs
  rw [s8_221PackedNode37Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode37.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode37RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode37 hr s8_221PackedNode37Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode37Guard ho hs

def s8_221PackedNode38 : ScalarNode := ⟨[1,8,28,166],[56,111,83],[],[]⟩
theorem s8_221PackedNode38Eq : s8_221Nodes[38]! = s8_221PackedNode38 := rfl
theorem s8_221PackedNode38Nodup : s8_221PackedNode38.vs.Nodup := by decide +kernel
theorem s8_221PackedNode38RangeB : (s8_221PackedNode38.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode38Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[38]! s8_221Cuts[38]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode38 5 = true
  decide +kernel
theorem s8_221PackedNode38Links : r78_scalarLinks s8_221Nodes 38 = true := by decide +kernel
theorem s8_221PackedNode38Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode38 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode38Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[38]!.vs.toFinset)
    (hs : s8_221Cuts[38]! < r78_cross s8_221Tab s8_221Nodes[38]!.vs.toFinset y) :
    y ∈ s8_221Nodes[38]!.ys ∨ y ∈ s8_221Nodes[38]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[38]!.vs.toFinset y at hs
  rw [s8_221PackedNode38Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode38.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode38RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode38 hr s8_221PackedNode38Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode38Guard ho hs

def s8_221PackedNode39 : ScalarNode := ⟨[1,8,28],[56,4],[],[(166,38)]⟩
theorem s8_221PackedNode39Eq : s8_221Nodes[39]! = s8_221PackedNode39 := rfl
theorem s8_221PackedNode39Nodup : s8_221PackedNode39.vs.Nodup := by decide +kernel
theorem s8_221PackedNode39RangeB : (s8_221PackedNode39.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode39Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[39]! s8_221Cuts[39]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode39 4 = true
  decide +kernel
theorem s8_221PackedNode39Links : r78_scalarLinks s8_221Nodes 39 = true := by decide +kernel
theorem s8_221PackedNode39Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode39 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode39Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[39]!.vs.toFinset)
    (hs : s8_221Cuts[39]! < r78_cross s8_221Tab s8_221Nodes[39]!.vs.toFinset y) :
    y ∈ s8_221Nodes[39]!.ys ∨ y ∈ s8_221Nodes[39]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[39]!.vs.toFinset y at hs
  rw [s8_221PackedNode39Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode39.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode39RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode39 hr s8_221PackedNode39Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode39Guard ho hs

end SunDistinctPowers.EightLocal.R78
