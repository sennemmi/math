import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode36 : ScalarNode := ⟨[1,4,126],[3],[],[]⟩
theorem s8_143PackedNode36Eq : s8_143Nodes[36]! = s8_143PackedNode36 := rfl
theorem s8_143PackedNode36Nodup : s8_143PackedNode36.vs.Nodup := by decide +kernel
theorem s8_143PackedNode36RangeB : (s8_143PackedNode36.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode36Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[36]! s8_143Cuts[36]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode36 4 = true
  decide +kernel
theorem s8_143PackedNode36Links : r78_scalarLinks s8_143Nodes 36 = true := by decide +kernel
theorem s8_143PackedNode36Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode36 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode36Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[36]!.vs.toFinset)
    (hs : s8_143Cuts[36]! < r78_cross s8_143Tab s8_143Nodes[36]!.vs.toFinset y) :
    y ∈ s8_143Nodes[36]!.ys ∨ y ∈ s8_143Nodes[36]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[36]!.vs.toFinset y at hs
  rw [s8_143PackedNode36Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode36.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode36RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode36 hr s8_143PackedNode36Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode36Guard ho hs

def s8_143PackedNode37 : ScalarNode := ⟨[1,5,21],[],[],[]⟩
theorem s8_143PackedNode37Eq : s8_143Nodes[37]! = s8_143PackedNode37 := rfl
theorem s8_143PackedNode37Nodup : s8_143PackedNode37.vs.Nodup := by decide +kernel
theorem s8_143PackedNode37RangeB : (s8_143PackedNode37.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode37Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[37]! s8_143Cuts[37]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode37 4 = true
  decide +kernel
theorem s8_143PackedNode37Links : r78_scalarLinks s8_143Nodes 37 = true := by decide +kernel
theorem s8_143PackedNode37Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode37 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode37Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[37]!.vs.toFinset)
    (hs : s8_143Cuts[37]! < r78_cross s8_143Tab s8_143Nodes[37]!.vs.toFinset y) :
    y ∈ s8_143Nodes[37]!.ys ∨ y ∈ s8_143Nodes[37]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[37]!.vs.toFinset y at hs
  rw [s8_143PackedNode37Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode37.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode37RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode37 hr s8_143PackedNode37Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode37Guard ho hs

def s8_143PackedNode38 : ScalarNode := ⟨[1,5,24],[],[],[]⟩
theorem s8_143PackedNode38Eq : s8_143Nodes[38]! = s8_143PackedNode38 := rfl
theorem s8_143PackedNode38Nodup : s8_143PackedNode38.vs.Nodup := by decide +kernel
theorem s8_143PackedNode38RangeB : (s8_143PackedNode38.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode38Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[38]! s8_143Cuts[38]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode38 4 = true
  decide +kernel
theorem s8_143PackedNode38Links : r78_scalarLinks s8_143Nodes 38 = true := by decide +kernel
theorem s8_143PackedNode38Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode38 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode38Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[38]!.vs.toFinset)
    (hs : s8_143Cuts[38]! < r78_cross s8_143Tab s8_143Nodes[38]!.vs.toFinset y) :
    y ∈ s8_143Nodes[38]!.ys ∨ y ∈ s8_143Nodes[38]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[38]!.vs.toFinset y at hs
  rw [s8_143PackedNode38Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode38.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode38RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode38 hr s8_143PackedNode38Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode38Guard ho hs

def s8_143PackedNode39 : ScalarNode := ⟨[1,5,25],[42,4],[],[]⟩
theorem s8_143PackedNode39Eq : s8_143Nodes[39]! = s8_143PackedNode39 := rfl
theorem s8_143PackedNode39Nodup : s8_143PackedNode39.vs.Nodup := by decide +kernel
theorem s8_143PackedNode39RangeB : (s8_143PackedNode39.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode39Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[39]! s8_143Cuts[39]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode39 3 = true
  decide +kernel
theorem s8_143PackedNode39Links : r78_scalarLinks s8_143Nodes 39 = true := by decide +kernel
theorem s8_143PackedNode39Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode39 3 0 143 = true := by decide +kernel
theorem s8_143PackedNode39Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[39]!.vs.toFinset)
    (hs : s8_143Cuts[39]! < r78_cross s8_143Tab s8_143Nodes[39]!.vs.toFinset y) :
    y ∈ s8_143Nodes[39]!.ys ∨ y ∈ s8_143Nodes[39]!.children.map Prod.fst := by
  change y < 143 at hy
  change 3 < r78_cross s8_143Tab s8_143Nodes[39]!.vs.toFinset y at hs
  rw [s8_143PackedNode39Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode39.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode39RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode39 hr s8_143PackedNode39Nodup
      (P:=3) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode39Guard ho hs

end SunDistinctPowers.EightLocal.R78
