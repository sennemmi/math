import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode72 : ScalarNode := ⟨[1,8,62],[4],[],[]⟩
theorem s8_143PackedNode72Eq : s8_143Nodes[72]! = s8_143PackedNode72 := rfl
theorem s8_143PackedNode72Nodup : s8_143PackedNode72.vs.Nodup := by decide +kernel
theorem s8_143PackedNode72RangeB : (s8_143PackedNode72.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode72Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[72]! s8_143Cuts[72]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode72 4 = true
  decide +kernel
theorem s8_143PackedNode72Links : r78_scalarLinks s8_143Nodes 72 = true := by decide +kernel
theorem s8_143PackedNode72Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode72 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode72Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[72]!.vs.toFinset)
    (hs : s8_143Cuts[72]! < r78_cross s8_143Tab s8_143Nodes[72]!.vs.toFinset y) :
    y ∈ s8_143Nodes[72]!.ys ∨ y ∈ s8_143Nodes[72]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[72]!.vs.toFinset y at hs
  rw [s8_143PackedNode72Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode72.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode72RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode72 hr s8_143PackedNode72Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode72Guard ho hs

def s8_143PackedNode73 : ScalarNode := ⟨[1,8,97],[2],[],[]⟩
theorem s8_143PackedNode73Eq : s8_143Nodes[73]! = s8_143PackedNode73 := rfl
theorem s8_143PackedNode73Nodup : s8_143PackedNode73.vs.Nodup := by decide +kernel
theorem s8_143PackedNode73RangeB : (s8_143PackedNode73.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode73Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[73]! s8_143Cuts[73]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode73 4 = true
  decide +kernel
theorem s8_143PackedNode73Links : r78_scalarLinks s8_143Nodes 73 = true := by decide +kernel
theorem s8_143PackedNode73Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode73 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode73Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[73]!.vs.toFinset)
    (hs : s8_143Cuts[73]! < r78_cross s8_143Tab s8_143Nodes[73]!.vs.toFinset y) :
    y ∈ s8_143Nodes[73]!.ys ∨ y ∈ s8_143Nodes[73]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[73]!.vs.toFinset y at hs
  rw [s8_143PackedNode73Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode73.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode73RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode73 hr s8_143PackedNode73Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode73Guard ho hs

def s8_143PackedNode74 : ScalarNode := ⟨[1,8,109],[2],[],[]⟩
theorem s8_143PackedNode74Eq : s8_143Nodes[74]! = s8_143PackedNode74 := rfl
theorem s8_143PackedNode74Nodup : s8_143PackedNode74.vs.Nodup := by decide +kernel
theorem s8_143PackedNode74RangeB : (s8_143PackedNode74.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode74Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[74]! s8_143Cuts[74]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode74 4 = true
  decide +kernel
theorem s8_143PackedNode74Links : r78_scalarLinks s8_143Nodes 74 = true := by decide +kernel
theorem s8_143PackedNode74Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode74 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode74Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[74]!.vs.toFinset)
    (hs : s8_143Cuts[74]! < r78_cross s8_143Tab s8_143Nodes[74]!.vs.toFinset y) :
    y ∈ s8_143Nodes[74]!.ys ∨ y ∈ s8_143Nodes[74]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[74]!.vs.toFinset y at hs
  rw [s8_143PackedNode74Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode74.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode74RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode74 hr s8_143PackedNode74Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode74Guard ho hs

def s8_143PackedNode75 : ScalarNode := ⟨[1,8,126],[4],[],[]⟩
theorem s8_143PackedNode75Eq : s8_143Nodes[75]! = s8_143PackedNode75 := rfl
theorem s8_143PackedNode75Nodup : s8_143PackedNode75.vs.Nodup := by decide +kernel
theorem s8_143PackedNode75RangeB : (s8_143PackedNode75.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode75Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[75]! s8_143Cuts[75]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode75 4 = true
  decide +kernel
theorem s8_143PackedNode75Links : r78_scalarLinks s8_143Nodes 75 = true := by decide +kernel
theorem s8_143PackedNode75Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode75 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode75Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[75]!.vs.toFinset)
    (hs : s8_143Cuts[75]! < r78_cross s8_143Tab s8_143Nodes[75]!.vs.toFinset y) :
    y ∈ s8_143Nodes[75]!.ys ∨ y ∈ s8_143Nodes[75]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[75]!.vs.toFinset y at hs
  rw [s8_143PackedNode75Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode75.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode75RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode75 hr s8_143PackedNode75Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode75Guard ho hs

end SunDistinctPowers.EightLocal.R78
