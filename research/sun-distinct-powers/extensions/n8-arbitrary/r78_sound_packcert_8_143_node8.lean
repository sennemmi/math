import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode8 : ScalarNode := ⟨[1,3,4,6,12,24],[8,2],[],[]⟩
theorem s8_143PackedNode8Eq : s8_143Nodes[8]! = s8_143PackedNode8 := rfl
theorem s8_143PackedNode8Nodup : s8_143PackedNode8.vs.Nodup := by decide +kernel
theorem s8_143PackedNode8RangeB : (s8_143PackedNode8.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode8Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[8]! s8_143Cuts[8]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode8 8 = true
  decide +kernel
theorem s8_143PackedNode8Links : r78_scalarLinks s8_143Nodes 8 = true := by decide +kernel
theorem s8_143PackedNode8Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode8 8 0 143 = true := by decide +kernel
theorem s8_143PackedNode8Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[8]!.vs.toFinset)
    (hs : s8_143Cuts[8]! < r78_cross s8_143Tab s8_143Nodes[8]!.vs.toFinset y) :
    y ∈ s8_143Nodes[8]!.ys ∨ y ∈ s8_143Nodes[8]!.children.map Prod.fst := by
  change y < 143 at hy
  change 8 < r78_cross s8_143Tab s8_143Nodes[8]!.vs.toFinset y at hs
  rw [s8_143PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode8.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode8 hr s8_143PackedNode8Nodup
      (P:=8) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode8Guard ho hs

def s8_143PackedNode9 : ScalarNode := ⟨[1,3,4,6,24],[8,2,73],[],[(12,8)]⟩
theorem s8_143PackedNode9Eq : s8_143Nodes[9]! = s8_143PackedNode9 := rfl
theorem s8_143PackedNode9Nodup : s8_143PackedNode9.vs.Nodup := by decide +kernel
theorem s8_143PackedNode9RangeB : (s8_143PackedNode9.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode9Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[9]! s8_143Cuts[9]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode9 6 = true
  decide +kernel
theorem s8_143PackedNode9Links : r78_scalarLinks s8_143Nodes 9 = true := by decide +kernel
theorem s8_143PackedNode9Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode9 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode9Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[9]!.vs.toFinset)
    (hs : s8_143Cuts[9]! < r78_cross s8_143Tab s8_143Nodes[9]!.vs.toFinset y) :
    y ∈ s8_143Nodes[9]!.ys ∨ y ∈ s8_143Nodes[9]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[9]!.vs.toFinset y at hs
  rw [s8_143PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode9.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode9 hr s8_143PackedNode9Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode9Guard ho hs

def s8_143PackedNode10 : ScalarNode := ⟨[1,3,6,24],[],[],[(4,9)]⟩
theorem s8_143PackedNode10Eq : s8_143Nodes[10]! = s8_143PackedNode10 := rfl
theorem s8_143PackedNode10Nodup : s8_143PackedNode10.vs.Nodup := by decide +kernel
theorem s8_143PackedNode10RangeB : (s8_143PackedNode10.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode10Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[10]! s8_143Cuts[10]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode10 6 = true
  decide +kernel
theorem s8_143PackedNode10Links : r78_scalarLinks s8_143Nodes 10 = true := by decide +kernel
theorem s8_143PackedNode10Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode10 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode10Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[10]!.vs.toFinset)
    (hs : s8_143Cuts[10]! < r78_cross s8_143Tab s8_143Nodes[10]!.vs.toFinset y) :
    y ∈ s8_143Nodes[10]!.ys ∨ y ∈ s8_143Nodes[10]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[10]!.vs.toFinset y at hs
  rw [s8_143PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode10.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode10 hr s8_143PackedNode10Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode10Guard ho hs

def s8_143PackedNode11 : ScalarNode := ⟨[1,3,24],[4],[],[(72,7),(6,10)]⟩
theorem s8_143PackedNode11Eq : s8_143Nodes[11]! = s8_143PackedNode11 := rfl
theorem s8_143PackedNode11Nodup : s8_143PackedNode11.vs.Nodup := by decide +kernel
theorem s8_143PackedNode11RangeB : (s8_143PackedNode11.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode11Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[11]! s8_143Cuts[11]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode11 4 = true
  decide +kernel
theorem s8_143PackedNode11Links : r78_scalarLinks s8_143Nodes 11 = true := by decide +kernel
theorem s8_143PackedNode11Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode11 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode11Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[11]!.vs.toFinset)
    (hs : s8_143Cuts[11]! < r78_cross s8_143Tab s8_143Nodes[11]!.vs.toFinset y) :
    y ∈ s8_143Nodes[11]!.ys ∨ y ∈ s8_143Nodes[11]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[11]!.vs.toFinset y at hs
  rw [s8_143PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode11.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode11 hr s8_143PackedNode11Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
