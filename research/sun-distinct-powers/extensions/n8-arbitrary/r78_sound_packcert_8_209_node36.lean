import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode36 : ScalarNode := ⟨[1,36,60],[],[],[]⟩
theorem s8_209PackedNode36Eq : s8_209Nodes[36]! = s8_209PackedNode36 := rfl
theorem s8_209PackedNode36Nodup : s8_209PackedNode36.vs.Nodup := by decide +kernel
theorem s8_209PackedNode36RangeB : (s8_209PackedNode36.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode36Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[36]! s8_209Cuts[36]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode36 4 = true
  decide +kernel
theorem s8_209PackedNode36Links : r78_scalarLinks s8_209Nodes 36 = true := by decide +kernel
theorem s8_209PackedNode36Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode36 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode36Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[36]!.vs.toFinset)
    (hs : s8_209Cuts[36]! < r78_cross s8_209Tab s8_209Nodes[36]!.vs.toFinset y) :
    y ∈ s8_209Nodes[36]!.ys ∨ y ∈ s8_209Nodes[36]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[36]!.vs.toFinset y at hs
  rw [s8_209PackedNode36Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode36.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode36RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode36 hr s8_209PackedNode36Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode36Guard ho hs

def s8_209PackedNode37 : ScalarNode := ⟨[1,36,84],[],[],[]⟩
theorem s8_209PackedNode37Eq : s8_209Nodes[37]! = s8_209PackedNode37 := rfl
theorem s8_209PackedNode37Nodup : s8_209PackedNode37.vs.Nodup := by decide +kernel
theorem s8_209PackedNode37RangeB : (s8_209PackedNode37.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode37Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[37]! s8_209Cuts[37]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode37 4 = true
  decide +kernel
theorem s8_209PackedNode37Links : r78_scalarLinks s8_209Nodes 37 = true := by decide +kernel
theorem s8_209PackedNode37Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode37 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode37Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[37]!.vs.toFinset)
    (hs : s8_209Cuts[37]! < r78_cross s8_209Tab s8_209Nodes[37]!.vs.toFinset y) :
    y ∈ s8_209Nodes[37]!.ys ∨ y ∈ s8_209Nodes[37]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[37]!.vs.toFinset y at hs
  rw [s8_209PackedNode37Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode37.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode37RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode37 hr s8_209PackedNode37Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode37Guard ho hs

def s8_209PackedNode38 : ScalarNode := ⟨[1,36,90],[],[],[]⟩
theorem s8_209PackedNode38Eq : s8_209Nodes[38]! = s8_209PackedNode38 := rfl
theorem s8_209PackedNode38Nodup : s8_209PackedNode38.vs.Nodup := by decide +kernel
theorem s8_209PackedNode38RangeB : (s8_209PackedNode38.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode38Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[38]! s8_209Cuts[38]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode38 4 = true
  decide +kernel
theorem s8_209PackedNode38Links : r78_scalarLinks s8_209Nodes 38 = true := by decide +kernel
theorem s8_209PackedNode38Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode38 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode38Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[38]!.vs.toFinset)
    (hs : s8_209Cuts[38]! < r78_cross s8_209Tab s8_209Nodes[38]!.vs.toFinset y) :
    y ∈ s8_209Nodes[38]!.ys ∨ y ∈ s8_209Nodes[38]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[38]!.vs.toFinset y at hs
  rw [s8_209PackedNode38Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode38.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode38RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode38 hr s8_209PackedNode38Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode38Guard ho hs

def s8_209PackedNode39 : ScalarNode := ⟨[1,36,126],[],[],[]⟩
theorem s8_209PackedNode39Eq : s8_209Nodes[39]! = s8_209PackedNode39 := rfl
theorem s8_209PackedNode39Nodup : s8_209PackedNode39.vs.Nodup := by decide +kernel
theorem s8_209PackedNode39RangeB : (s8_209PackedNode39.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode39Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[39]! s8_209Cuts[39]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode39 4 = true
  decide +kernel
theorem s8_209PackedNode39Links : r78_scalarLinks s8_209Nodes 39 = true := by decide +kernel
theorem s8_209PackedNode39Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode39 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode39Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[39]!.vs.toFinset)
    (hs : s8_209Cuts[39]! < r78_cross s8_209Tab s8_209Nodes[39]!.vs.toFinset y) :
    y ∈ s8_209Nodes[39]!.ys ∨ y ∈ s8_209Nodes[39]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[39]!.vs.toFinset y at hs
  rw [s8_209PackedNode39Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode39.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode39RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode39 hr s8_209PackedNode39Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode39Guard ho hs

end SunDistinctPowers.EightLocal.R78
