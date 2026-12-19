import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode76 : ScalarNode := ⟨[1,21,37],[],[],[]⟩
theorem s8_143PackedNode76Eq : s8_143Nodes[76]! = s8_143PackedNode76 := rfl
theorem s8_143PackedNode76Nodup : s8_143PackedNode76.vs.Nodup := by decide +kernel
theorem s8_143PackedNode76RangeB : (s8_143PackedNode76.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode76Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[76]! s8_143Cuts[76]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode76 4 = true
  decide +kernel
theorem s8_143PackedNode76Links : r78_scalarLinks s8_143Nodes 76 = true := by decide +kernel
theorem s8_143PackedNode76Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode76 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode76Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[76]!.vs.toFinset)
    (hs : s8_143Cuts[76]! < r78_cross s8_143Tab s8_143Nodes[76]!.vs.toFinset y) :
    y ∈ s8_143Nodes[76]!.ys ∨ y ∈ s8_143Nodes[76]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[76]!.vs.toFinset y at hs
  rw [s8_143PackedNode76Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode76.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode76RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode76 hr s8_143PackedNode76Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode76Guard ho hs

def s8_143PackedNode77 : ScalarNode := ⟨[1,21,74],[],[],[]⟩
theorem s8_143PackedNode77Eq : s8_143Nodes[77]! = s8_143PackedNode77 := rfl
theorem s8_143PackedNode77Nodup : s8_143PackedNode77.vs.Nodup := by decide +kernel
theorem s8_143PackedNode77RangeB : (s8_143PackedNode77.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode77Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[77]! s8_143Cuts[77]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode77 4 = true
  decide +kernel
theorem s8_143PackedNode77Links : r78_scalarLinks s8_143Nodes 77 = true := by decide +kernel
theorem s8_143PackedNode77Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode77 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode77Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[77]!.vs.toFinset)
    (hs : s8_143Cuts[77]! < r78_cross s8_143Tab s8_143Nodes[77]!.vs.toFinset y) :
    y ∈ s8_143Nodes[77]!.ys ∨ y ∈ s8_143Nodes[77]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[77]!.vs.toFinset y at hs
  rw [s8_143PackedNode77Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode77.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode77RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode77 hr s8_143PackedNode77Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode77Guard ho hs

def s8_143PackedNode78 : ScalarNode := ⟨[1,29,74],[],[],[]⟩
theorem s8_143PackedNode78Eq : s8_143Nodes[78]! = s8_143PackedNode78 := rfl
theorem s8_143PackedNode78Nodup : s8_143PackedNode78.vs.Nodup := by decide +kernel
theorem s8_143PackedNode78RangeB : (s8_143PackedNode78.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode78Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[78]! s8_143Cuts[78]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode78 4 = true
  decide +kernel
theorem s8_143PackedNode78Links : r78_scalarLinks s8_143Nodes 78 = true := by decide +kernel
theorem s8_143PackedNode78Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode78 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode78Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[78]!.vs.toFinset)
    (hs : s8_143Cuts[78]! < r78_cross s8_143Tab s8_143Nodes[78]!.vs.toFinset y) :
    y ∈ s8_143Nodes[78]!.ys ∨ y ∈ s8_143Nodes[78]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[78]!.vs.toFinset y at hs
  rw [s8_143PackedNode78Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode78.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode78RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode78 hr s8_143PackedNode78Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode78Guard ho hs

def s8_143PackedNode79 : ScalarNode := ⟨[1,29,75],[],[],[]⟩
theorem s8_143PackedNode79Eq : s8_143Nodes[79]! = s8_143PackedNode79 := rfl
theorem s8_143PackedNode79Nodup : s8_143PackedNode79.vs.Nodup := by decide +kernel
theorem s8_143PackedNode79RangeB : (s8_143PackedNode79.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode79Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[79]! s8_143Cuts[79]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode79 4 = true
  decide +kernel
theorem s8_143PackedNode79Links : r78_scalarLinks s8_143Nodes 79 = true := by decide +kernel
theorem s8_143PackedNode79Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode79 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode79Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[79]!.vs.toFinset)
    (hs : s8_143Cuts[79]! < r78_cross s8_143Tab s8_143Nodes[79]!.vs.toFinset y) :
    y ∈ s8_143Nodes[79]!.ys ∨ y ∈ s8_143Nodes[79]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[79]!.vs.toFinset y at hs
  rw [s8_143PackedNode79Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode79.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode79RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode79 hr s8_143PackedNode79Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode79Guard ho hs

end SunDistinctPowers.EightLocal.R78
