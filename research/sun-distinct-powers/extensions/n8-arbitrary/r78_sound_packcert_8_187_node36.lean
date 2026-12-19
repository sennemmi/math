import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode36 : ScalarNode := ⟨[1,7,141],[3],[],[]⟩
theorem s8_187PackedNode36Eq : s8_187Nodes[36]! = s8_187PackedNode36 := rfl
theorem s8_187PackedNode36Nodup : s8_187PackedNode36.vs.Nodup := by decide +kernel
theorem s8_187PackedNode36RangeB : (s8_187PackedNode36.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode36Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[36]! s8_187Cuts[36]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode36 4 = true
  decide +kernel
theorem s8_187PackedNode36Links : r78_scalarLinks s8_187Nodes 36 = true := by decide +kernel
theorem s8_187PackedNode36Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode36 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode36Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[36]!.vs.toFinset)
    (hs : s8_187Cuts[36]! < r78_cross s8_187Tab s8_187Nodes[36]!.vs.toFinset y) :
    y ∈ s8_187Nodes[36]!.ys ∨ y ∈ s8_187Nodes[36]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[36]!.vs.toFinset y at hs
  rw [s8_187PackedNode36Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode36.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode36RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode36 hr s8_187PackedNode36Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode36Guard ho hs

def s8_187PackedNode37 : ScalarNode := ⟨[1,7,164],[141],[],[]⟩
theorem s8_187PackedNode37Eq : s8_187Nodes[37]! = s8_187PackedNode37 := rfl
theorem s8_187PackedNode37Nodup : s8_187PackedNode37.vs.Nodup := by decide +kernel
theorem s8_187PackedNode37RangeB : (s8_187PackedNode37.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode37Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[37]! s8_187Cuts[37]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode37 4 = true
  decide +kernel
theorem s8_187PackedNode37Links : r78_scalarLinks s8_187Nodes 37 = true := by decide +kernel
theorem s8_187PackedNode37Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode37 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode37Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[37]!.vs.toFinset)
    (hs : s8_187Cuts[37]! < r78_cross s8_187Tab s8_187Nodes[37]!.vs.toFinset y) :
    y ∈ s8_187Nodes[37]!.ys ∨ y ∈ s8_187Nodes[37]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[37]!.vs.toFinset y at hs
  rw [s8_187PackedNode37Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode37.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode37RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode37 hr s8_187PackedNode37Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode37Guard ho hs

def s8_187PackedNode38 : ScalarNode := ⟨[1,8,64],[32,2],[],[]⟩
theorem s8_187PackedNode38Eq : s8_187Nodes[38]! = s8_187PackedNode38 := rfl
theorem s8_187PackedNode38Nodup : s8_187PackedNode38.vs.Nodup := by decide +kernel
theorem s8_187PackedNode38RangeB : (s8_187PackedNode38.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode38Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[38]! s8_187Cuts[38]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode38 4 = true
  decide +kernel
theorem s8_187PackedNode38Links : r78_scalarLinks s8_187Nodes 38 = true := by decide +kernel
theorem s8_187PackedNode38Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode38 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode38Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[38]!.vs.toFinset)
    (hs : s8_187Cuts[38]! < r78_cross s8_187Tab s8_187Nodes[38]!.vs.toFinset y) :
    y ∈ s8_187Nodes[38]!.ys ∨ y ∈ s8_187Nodes[38]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[38]!.vs.toFinset y at hs
  rw [s8_187PackedNode38Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode38.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode38RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode38 hr s8_187PackedNode38Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode38Guard ho hs

def s8_187PackedNode39 : ScalarNode := ⟨[1,8,81],[2],[],[]⟩
theorem s8_187PackedNode39Eq : s8_187Nodes[39]! = s8_187PackedNode39 := rfl
theorem s8_187PackedNode39Nodup : s8_187PackedNode39.vs.Nodup := by decide +kernel
theorem s8_187PackedNode39RangeB : (s8_187PackedNode39.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode39Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[39]! s8_187Cuts[39]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode39 4 = true
  decide +kernel
theorem s8_187PackedNode39Links : r78_scalarLinks s8_187Nodes 39 = true := by decide +kernel
theorem s8_187PackedNode39Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode39 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode39Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[39]!.vs.toFinset)
    (hs : s8_187Cuts[39]! < r78_cross s8_187Tab s8_187Nodes[39]!.vs.toFinset y) :
    y ∈ s8_187Nodes[39]!.ys ∨ y ∈ s8_187Nodes[39]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[39]!.vs.toFinset y at hs
  rw [s8_187PackedNode39Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode39.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode39RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode39 hr s8_187PackedNode39Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode39Guard ho hs

end SunDistinctPowers.EightLocal.R78
