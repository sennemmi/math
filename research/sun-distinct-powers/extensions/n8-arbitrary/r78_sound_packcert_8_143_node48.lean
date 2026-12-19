import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode48 : ScalarNode := ⟨[1,6,42],[4,2],[],[]⟩
theorem s8_143PackedNode48Eq : s8_143Nodes[48]! = s8_143PackedNode48 := rfl
theorem s8_143PackedNode48Nodup : s8_143PackedNode48.vs.Nodup := by decide +kernel
theorem s8_143PackedNode48RangeB : (s8_143PackedNode48.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode48Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[48]! s8_143Cuts[48]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode48 4 = true
  decide +kernel
theorem s8_143PackedNode48Links : r78_scalarLinks s8_143Nodes 48 = true := by decide +kernel
theorem s8_143PackedNode48Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode48 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode48Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[48]!.vs.toFinset)
    (hs : s8_143Cuts[48]! < r78_cross s8_143Tab s8_143Nodes[48]!.vs.toFinset y) :
    y ∈ s8_143Nodes[48]!.ys ∨ y ∈ s8_143Nodes[48]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[48]!.vs.toFinset y at hs
  rw [s8_143PackedNode48Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode48.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode48RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode48 hr s8_143PackedNode48Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode48Guard ho hs

def s8_143PackedNode49 : ScalarNode := ⟨[1,6,62],[4,3],[],[]⟩
theorem s8_143PackedNode49Eq : s8_143Nodes[49]! = s8_143PackedNode49 := rfl
theorem s8_143PackedNode49Nodup : s8_143PackedNode49.vs.Nodup := by decide +kernel
theorem s8_143PackedNode49RangeB : (s8_143PackedNode49.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode49Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[49]! s8_143Cuts[49]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode49 4 = true
  decide +kernel
theorem s8_143PackedNode49Links : r78_scalarLinks s8_143Nodes 49 = true := by decide +kernel
theorem s8_143PackedNode49Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode49 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode49Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[49]!.vs.toFinset)
    (hs : s8_143Cuts[49]! < r78_cross s8_143Tab s8_143Nodes[49]!.vs.toFinset y) :
    y ∈ s8_143Nodes[49]!.ys ∨ y ∈ s8_143Nodes[49]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[49]!.vs.toFinset y at hs
  rw [s8_143PackedNode49Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode49.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode49RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode49 hr s8_143PackedNode49Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode49Guard ho hs

def s8_143PackedNode50 : ScalarNode := ⟨[1,6,73,82],[3,2],[],[]⟩
theorem s8_143PackedNode50Eq : s8_143Nodes[50]! = s8_143PackedNode50 := rfl
theorem s8_143PackedNode50Nodup : s8_143PackedNode50.vs.Nodup := by decide +kernel
theorem s8_143PackedNode50RangeB : (s8_143PackedNode50.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode50Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[50]! s8_143Cuts[50]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode50 5 = true
  decide +kernel
theorem s8_143PackedNode50Links : r78_scalarLinks s8_143Nodes 50 = true := by decide +kernel
theorem s8_143PackedNode50Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode50 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode50Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[50]!.vs.toFinset)
    (hs : s8_143Cuts[50]! < r78_cross s8_143Tab s8_143Nodes[50]!.vs.toFinset y) :
    y ∈ s8_143Nodes[50]!.ys ∨ y ∈ s8_143Nodes[50]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[50]!.vs.toFinset y at hs
  rw [s8_143PackedNode50Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode50.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode50RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode50 hr s8_143PackedNode50Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode50Guard ho hs

def s8_143PackedNode51 : ScalarNode := ⟨[1,6,82],[3,2],[],[(73,50)]⟩
theorem s8_143PackedNode51Eq : s8_143Nodes[51]! = s8_143PackedNode51 := rfl
theorem s8_143PackedNode51Nodup : s8_143PackedNode51.vs.Nodup := by decide +kernel
theorem s8_143PackedNode51RangeB : (s8_143PackedNode51.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode51Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[51]! s8_143Cuts[51]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode51 4 = true
  decide +kernel
theorem s8_143PackedNode51Links : r78_scalarLinks s8_143Nodes 51 = true := by decide +kernel
theorem s8_143PackedNode51Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode51 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode51Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[51]!.vs.toFinset)
    (hs : s8_143Cuts[51]! < r78_cross s8_143Tab s8_143Nodes[51]!.vs.toFinset y) :
    y ∈ s8_143Nodes[51]!.ys ∨ y ∈ s8_143Nodes[51]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[51]!.vs.toFinset y at hs
  rw [s8_143PackedNode51Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode51.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode51RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode51 hr s8_143PackedNode51Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode51Guard ho hs

end SunDistinctPowers.EightLocal.R78
