import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode8 : ScalarNode := ⟨[1,3,117,141],[164,95,47],[],[(94,7)]⟩
theorem s8_187PackedNode8Eq : s8_187Nodes[8]! = s8_187PackedNode8 := rfl
theorem s8_187PackedNode8Nodup : s8_187PackedNode8.vs.Nodup := by decide +kernel
theorem s8_187PackedNode8RangeB : (s8_187PackedNode8.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode8Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[8]! s8_187Cuts[8]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode8 5 = true
  decide +kernel
theorem s8_187PackedNode8Links : r78_scalarLinks s8_187Nodes 8 = true := by decide +kernel
theorem s8_187PackedNode8Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode8 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode8Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[8]!.vs.toFinset)
    (hs : s8_187Cuts[8]! < r78_cross s8_187Tab s8_187Nodes[8]!.vs.toFinset y) :
    y ∈ s8_187Nodes[8]!.ys ∨ y ∈ s8_187Nodes[8]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[8]!.vs.toFinset y at hs
  rw [s8_187PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode8.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode8 hr s8_187PackedNode8Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode8Guard ho hs

def s8_187PackedNode9 : ScalarNode := ⟨[1,3,94,117],[],[],[(141,7)]⟩
theorem s8_187PackedNode9Eq : s8_187Nodes[9]! = s8_187PackedNode9 := rfl
theorem s8_187PackedNode9Nodup : s8_187PackedNode9.vs.Nodup := by decide +kernel
theorem s8_187PackedNode9RangeB : (s8_187PackedNode9.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode9Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[9]! s8_187Cuts[9]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode9 6 = true
  decide +kernel
theorem s8_187PackedNode9Links : r78_scalarLinks s8_187Nodes 9 = true := by decide +kernel
theorem s8_187PackedNode9Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode9 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode9Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[9]!.vs.toFinset)
    (hs : s8_187Cuts[9]! < r78_cross s8_187Tab s8_187Nodes[9]!.vs.toFinset y) :
    y ∈ s8_187Nodes[9]!.ys ∨ y ∈ s8_187Nodes[9]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[9]!.vs.toFinset y at hs
  rw [s8_187PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode9.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode9 hr s8_187PackedNode9Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode9Guard ho hs

def s8_187PackedNode10 : ScalarNode := ⟨[1,3,117],[4],[],[(141,8),(94,9)]⟩
theorem s8_187PackedNode10Eq : s8_187Nodes[10]! = s8_187PackedNode10 := rfl
theorem s8_187PackedNode10Nodup : s8_187PackedNode10.vs.Nodup := by decide +kernel
theorem s8_187PackedNode10RangeB : (s8_187PackedNode10.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode10Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[10]! s8_187Cuts[10]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode10 4 = true
  decide +kernel
theorem s8_187PackedNode10Links : r78_scalarLinks s8_187Nodes 10 = true := by decide +kernel
theorem s8_187PackedNode10Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode10 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode10Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[10]!.vs.toFinset)
    (hs : s8_187Cuts[10]! < r78_cross s8_187Tab s8_187Nodes[10]!.vs.toFinset y) :
    y ∈ s8_187Nodes[10]!.ys ∨ y ∈ s8_187Nodes[10]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[10]!.vs.toFinset y at hs
  rw [s8_187PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode10.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode10 hr s8_187PackedNode10Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode10Guard ho hs

def s8_187PackedNode11 : ScalarNode := ⟨[1,4,6,8,12,24],[3],[],[]⟩
theorem s8_187PackedNode11Eq : s8_187Nodes[11]! = s8_187PackedNode11 := rfl
theorem s8_187PackedNode11Nodup : s8_187PackedNode11.vs.Nodup := by decide +kernel
theorem s8_187PackedNode11RangeB : (s8_187PackedNode11.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode11Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[11]! s8_187Cuts[11]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode11 9 = true
  decide +kernel
theorem s8_187PackedNode11Links : r78_scalarLinks s8_187Nodes 11 = true := by decide +kernel
theorem s8_187PackedNode11Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode11 9 0 187 = true := by decide +kernel
theorem s8_187PackedNode11Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[11]!.vs.toFinset)
    (hs : s8_187Cuts[11]! < r78_cross s8_187Tab s8_187Nodes[11]!.vs.toFinset y) :
    y ∈ s8_187Nodes[11]!.ys ∨ y ∈ s8_187Nodes[11]!.children.map Prod.fst := by
  change y < 187 at hy
  change 9 < r78_cross s8_187Tab s8_187Nodes[11]!.vs.toFinset y at hs
  rw [s8_187PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode11.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode11 hr s8_187PackedNode11Nodup
      (P:=9) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
