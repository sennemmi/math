import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode52 : ScalarNode := ⟨[1,6,109],[73,2],[],[]⟩
theorem s8_143PackedNode52Eq : s8_143Nodes[52]! = s8_143PackedNode52 := rfl
theorem s8_143PackedNode52Nodup : s8_143PackedNode52.vs.Nodup := by decide +kernel
theorem s8_143PackedNode52RangeB : (s8_143PackedNode52.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode52Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[52]! s8_143Cuts[52]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode52 4 = true
  decide +kernel
theorem s8_143PackedNode52Links : r78_scalarLinks s8_143Nodes 52 = true := by decide +kernel
theorem s8_143PackedNode52Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode52 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode52Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[52]!.vs.toFinset)
    (hs : s8_143Cuts[52]! < r78_cross s8_143Tab s8_143Nodes[52]!.vs.toFinset y) :
    y ∈ s8_143Nodes[52]!.ys ∨ y ∈ s8_143Nodes[52]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[52]!.vs.toFinset y at hs
  rw [s8_143PackedNode52Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode52.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode52RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode52 hr s8_143PackedNode52Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode52Guard ho hs

def s8_143PackedNode53 : ScalarNode := ⟨[1,6,126],[4,3],[],[]⟩
theorem s8_143PackedNode53Eq : s8_143Nodes[53]! = s8_143PackedNode53 := rfl
theorem s8_143PackedNode53Nodup : s8_143PackedNode53.vs.Nodup := by decide +kernel
theorem s8_143PackedNode53RangeB : (s8_143PackedNode53.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode53Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[53]! s8_143Cuts[53]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode53 4 = true
  decide +kernel
theorem s8_143PackedNode53Links : r78_scalarLinks s8_143Nodes 53 = true := by decide +kernel
theorem s8_143PackedNode53Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode53 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode53Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[53]!.vs.toFinset)
    (hs : s8_143Cuts[53]! < r78_cross s8_143Tab s8_143Nodes[53]!.vs.toFinset y) :
    y ∈ s8_143Nodes[53]!.ys ∨ y ∈ s8_143Nodes[53]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[53]!.vs.toFinset y at hs
  rw [s8_143PackedNode53Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode53.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode53RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode53 hr s8_143PackedNode53Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode53Guard ho hs

def s8_143PackedNode54 : ScalarNode := ⟨[1,7,37],[],[],[]⟩
theorem s8_143PackedNode54Eq : s8_143Nodes[54]! = s8_143PackedNode54 := rfl
theorem s8_143PackedNode54Nodup : s8_143PackedNode54.vs.Nodup := by decide +kernel
theorem s8_143PackedNode54RangeB : (s8_143PackedNode54.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode54Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[54]! s8_143Cuts[54]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode54 4 = true
  decide +kernel
theorem s8_143PackedNode54Links : r78_scalarLinks s8_143Nodes 54 = true := by decide +kernel
theorem s8_143PackedNode54Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode54 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode54Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[54]!.vs.toFinset)
    (hs : s8_143Cuts[54]! < r78_cross s8_143Tab s8_143Nodes[54]!.vs.toFinset y) :
    y ∈ s8_143Nodes[54]!.ys ∨ y ∈ s8_143Nodes[54]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[54]!.vs.toFinset y at hs
  rw [s8_143PackedNode54Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode54.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode54RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode54 hr s8_143PackedNode54Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode54Guard ho hs

def s8_143PackedNode55 : ScalarNode := ⟨[1,7,41,109],[75,82],[],[]⟩
theorem s8_143PackedNode55Eq : s8_143Nodes[55]! = s8_143PackedNode55 := rfl
theorem s8_143PackedNode55Nodup : s8_143PackedNode55.vs.Nodup := by decide +kernel
theorem s8_143PackedNode55RangeB : (s8_143PackedNode55.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode55Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[55]! s8_143Cuts[55]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode55 5 = true
  decide +kernel
theorem s8_143PackedNode55Links : r78_scalarLinks s8_143Nodes 55 = true := by decide +kernel
theorem s8_143PackedNode55Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode55 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode55Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[55]!.vs.toFinset)
    (hs : s8_143Cuts[55]! < r78_cross s8_143Tab s8_143Nodes[55]!.vs.toFinset y) :
    y ∈ s8_143Nodes[55]!.ys ∨ y ∈ s8_143Nodes[55]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[55]!.vs.toFinset y at hs
  rw [s8_143PackedNode55Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode55.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode55RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode55 hr s8_143PackedNode55Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode55Guard ho hs

end SunDistinctPowers.EightLocal.R78
