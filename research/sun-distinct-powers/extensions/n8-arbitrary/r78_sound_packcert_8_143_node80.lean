import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode80 : ScalarNode := ⟨[1,29,90],[],[],[]⟩
theorem s8_143PackedNode80Eq : s8_143Nodes[80]! = s8_143PackedNode80 := rfl
theorem s8_143PackedNode80Nodup : s8_143PackedNode80.vs.Nodup := by decide +kernel
theorem s8_143PackedNode80RangeB : (s8_143PackedNode80.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode80Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[80]! s8_143Cuts[80]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode80 4 = true
  decide +kernel
theorem s8_143PackedNode80Links : r78_scalarLinks s8_143Nodes 80 = true := by decide +kernel
theorem s8_143PackedNode80Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode80 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode80Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[80]!.vs.toFinset)
    (hs : s8_143Cuts[80]! < r78_cross s8_143Tab s8_143Nodes[80]!.vs.toFinset y) :
    y ∈ s8_143Nodes[80]!.ys ∨ y ∈ s8_143Nodes[80]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[80]!.vs.toFinset y at hs
  rw [s8_143PackedNode80Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode80.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode80RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode80 hr s8_143PackedNode80Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode80Guard ho hs

def s8_143PackedNode81 : ScalarNode := ⟨[1,30,42],[126,48,36,25],[],[]⟩
theorem s8_143PackedNode81Eq : s8_143Nodes[81]! = s8_143PackedNode81 := rfl
theorem s8_143PackedNode81Nodup : s8_143PackedNode81.vs.Nodup := by decide +kernel
theorem s8_143PackedNode81RangeB : (s8_143PackedNode81.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode81Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[81]! s8_143Cuts[81]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode81 3 = true
  decide +kernel
theorem s8_143PackedNode81Links : r78_scalarLinks s8_143Nodes 81 = true := by decide +kernel
theorem s8_143PackedNode81Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode81 3 0 143 = true := by decide +kernel
theorem s8_143PackedNode81Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[81]!.vs.toFinset)
    (hs : s8_143Cuts[81]! < r78_cross s8_143Tab s8_143Nodes[81]!.vs.toFinset y) :
    y ∈ s8_143Nodes[81]!.ys ∨ y ∈ s8_143Nodes[81]!.children.map Prod.fst := by
  change y < 143 at hy
  change 3 < r78_cross s8_143Tab s8_143Nodes[81]!.vs.toFinset y at hs
  rw [s8_143PackedNode81Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode81.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode81RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode81 hr s8_143PackedNode81Nodup
      (P:=3) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode81Guard ho hs

def s8_143PackedNode82 : ScalarNode := ⟨[1,37,58],[],[],[]⟩
theorem s8_143PackedNode82Eq : s8_143Nodes[82]! = s8_143PackedNode82 := rfl
theorem s8_143PackedNode82Nodup : s8_143PackedNode82.vs.Nodup := by decide +kernel
theorem s8_143PackedNode82RangeB : (s8_143PackedNode82.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode82Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[82]! s8_143Cuts[82]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode82 4 = true
  decide +kernel
theorem s8_143PackedNode82Links : r78_scalarLinks s8_143Nodes 82 = true := by decide +kernel
theorem s8_143PackedNode82Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode82 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode82Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[82]!.vs.toFinset)
    (hs : s8_143Cuts[82]! < r78_cross s8_143Tab s8_143Nodes[82]!.vs.toFinset y) :
    y ∈ s8_143Nodes[82]!.ys ∨ y ∈ s8_143Nodes[82]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[82]!.vs.toFinset y at hs
  rw [s8_143PackedNode82Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode82.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode82RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode82 hr s8_143PackedNode82Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode82Guard ho hs

def s8_143PackedNode83 : ScalarNode := ⟨[1,75,90],[],[],[]⟩
theorem s8_143PackedNode83Eq : s8_143Nodes[83]! = s8_143PackedNode83 := rfl
theorem s8_143PackedNode83Nodup : s8_143PackedNode83.vs.Nodup := by decide +kernel
theorem s8_143PackedNode83RangeB : (s8_143PackedNode83.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode83Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[83]! s8_143Cuts[83]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode83 4 = true
  decide +kernel
theorem s8_143PackedNode83Links : r78_scalarLinks s8_143Nodes 83 = true := by decide +kernel
theorem s8_143PackedNode83Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode83 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode83Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[83]!.vs.toFinset)
    (hs : s8_143Cuts[83]! < r78_cross s8_143Tab s8_143Nodes[83]!.vs.toFinset y) :
    y ∈ s8_143Nodes[83]!.ys ∨ y ∈ s8_143Nodes[83]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[83]!.vs.toFinset y at hs
  rw [s8_143PackedNode83Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode83.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode83RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode83 hr s8_143PackedNode83Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode83Guard ho hs

end SunDistinctPowers.EightLocal.R78
