import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode68 : ScalarNode := ⟨[1,7,116],[],[],[]⟩
theorem s8_143PackedNode68Eq : s8_143Nodes[68]! = s8_143PackedNode68 := rfl
theorem s8_143PackedNode68Nodup : s8_143PackedNode68.vs.Nodup := by decide +kernel
theorem s8_143PackedNode68RangeB : (s8_143PackedNode68.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode68Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[68]! s8_143Cuts[68]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode68 4 = true
  decide +kernel
theorem s8_143PackedNode68Links : r78_scalarLinks s8_143Nodes 68 = true := by decide +kernel
theorem s8_143PackedNode68Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode68 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode68Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[68]!.vs.toFinset)
    (hs : s8_143Cuts[68]! < r78_cross s8_143Tab s8_143Nodes[68]!.vs.toFinset y) :
    y ∈ s8_143Nodes[68]!.ys ∨ y ∈ s8_143Nodes[68]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[68]!.vs.toFinset y at hs
  rw [s8_143PackedNode68Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode68.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode68RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode68 hr s8_143PackedNode68Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode68Guard ho hs

def s8_143PackedNode69 : ScalarNode := ⟨[1,7,120],[],[],[]⟩
theorem s8_143PackedNode69Eq : s8_143Nodes[69]! = s8_143PackedNode69 := rfl
theorem s8_143PackedNode69Nodup : s8_143PackedNode69.vs.Nodup := by decide +kernel
theorem s8_143PackedNode69RangeB : (s8_143PackedNode69.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode69Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[69]! s8_143Cuts[69]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode69 4 = true
  decide +kernel
theorem s8_143PackedNode69Links : r78_scalarLinks s8_143Nodes 69 = true := by decide +kernel
theorem s8_143PackedNode69Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode69 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode69Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[69]!.vs.toFinset)
    (hs : s8_143Cuts[69]! < r78_cross s8_143Tab s8_143Nodes[69]!.vs.toFinset y) :
    y ∈ s8_143Nodes[69]!.ys ∨ y ∈ s8_143Nodes[69]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[69]!.vs.toFinset y at hs
  rw [s8_143PackedNode69Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode69.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode69RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode69 hr s8_143PackedNode69Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode69Guard ho hs

def s8_143PackedNode70 : ScalarNode := ⟨[1,8,25],[4],[],[]⟩
theorem s8_143PackedNode70Eq : s8_143Nodes[70]! = s8_143PackedNode70 := rfl
theorem s8_143PackedNode70Nodup : s8_143PackedNode70.vs.Nodup := by decide +kernel
theorem s8_143PackedNode70RangeB : (s8_143PackedNode70.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode70Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[70]! s8_143Cuts[70]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode70 4 = true
  decide +kernel
theorem s8_143PackedNode70Links : r78_scalarLinks s8_143Nodes 70 = true := by decide +kernel
theorem s8_143PackedNode70Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode70 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode70Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[70]!.vs.toFinset)
    (hs : s8_143Cuts[70]! < r78_cross s8_143Tab s8_143Nodes[70]!.vs.toFinset y) :
    y ∈ s8_143Nodes[70]!.ys ∨ y ∈ s8_143Nodes[70]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[70]!.vs.toFinset y at hs
  rw [s8_143PackedNode70Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode70.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode70RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode70 hr s8_143PackedNode70Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode70Guard ho hs

def s8_143PackedNode71 : ScalarNode := ⟨[1,8,50],[2],[],[]⟩
theorem s8_143PackedNode71Eq : s8_143Nodes[71]! = s8_143PackedNode71 := rfl
theorem s8_143PackedNode71Nodup : s8_143PackedNode71.vs.Nodup := by decide +kernel
theorem s8_143PackedNode71RangeB : (s8_143PackedNode71.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode71Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[71]! s8_143Cuts[71]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode71 4 = true
  decide +kernel
theorem s8_143PackedNode71Links : r78_scalarLinks s8_143Nodes 71 = true := by decide +kernel
theorem s8_143PackedNode71Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode71 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode71Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[71]!.vs.toFinset)
    (hs : s8_143Cuts[71]! < r78_cross s8_143Tab s8_143Nodes[71]!.vs.toFinset y) :
    y ∈ s8_143Nodes[71]!.ys ∨ y ∈ s8_143Nodes[71]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[71]!.vs.toFinset y at hs
  rw [s8_143PackedNode71Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode71.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode71RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode71 hr s8_143PackedNode71Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode71Guard ho hs

end SunDistinctPowers.EightLocal.R78
