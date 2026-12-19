import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode40 : ScalarNode := ⟨[1,8,134],[4],[],[]⟩
theorem s8_187PackedNode40Eq : s8_187Nodes[40]! = s8_187PackedNode40 := rfl
theorem s8_187PackedNode40Nodup : s8_187PackedNode40.vs.Nodup := by decide +kernel
theorem s8_187PackedNode40RangeB : (s8_187PackedNode40.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode40Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[40]! s8_187Cuts[40]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode40 4 = true
  decide +kernel
theorem s8_187PackedNode40Links : r78_scalarLinks s8_187Nodes 40 = true := by decide +kernel
theorem s8_187PackedNode40Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode40 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode40Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[40]!.vs.toFinset)
    (hs : s8_187Cuts[40]! < r78_cross s8_187Tab s8_187Nodes[40]!.vs.toFinset y) :
    y ∈ s8_187Nodes[40]!.ys ∨ y ∈ s8_187Nodes[40]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[40]!.vs.toFinset y at hs
  rw [s8_187PackedNode40Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode40.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode40RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode40 hr s8_187PackedNode40Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode40Guard ho hs

def s8_187PackedNode41 : ScalarNode := ⟨[1,27,65],[63,2],[],[]⟩
theorem s8_187PackedNode41Eq : s8_187Nodes[41]! = s8_187PackedNode41 := rfl
theorem s8_187PackedNode41Nodup : s8_187PackedNode41.vs.Nodup := by decide +kernel
theorem s8_187PackedNode41RangeB : (s8_187PackedNode41.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode41Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[41]! s8_187Cuts[41]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode41 4 = true
  decide +kernel
theorem s8_187PackedNode41Links : r78_scalarLinks s8_187Nodes 41 = true := by decide +kernel
theorem s8_187PackedNode41Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode41 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode41Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[41]!.vs.toFinset)
    (hs : s8_187Cuts[41]! < r78_cross s8_187Tab s8_187Nodes[41]!.vs.toFinset y) :
    y ∈ s8_187Nodes[41]!.ys ∨ y ∈ s8_187Nodes[41]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[41]!.vs.toFinset y at hs
  rw [s8_187PackedNode41Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode41.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode41RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode41 hr s8_187PackedNode41Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode41Guard ho hs

def s8_187PackedNode42 : ScalarNode := ⟨[1,27,127],[134,107],[],[]⟩
theorem s8_187PackedNode42Eq : s8_187Nodes[42]! = s8_187PackedNode42 := rfl
theorem s8_187PackedNode42Nodup : s8_187PackedNode42.vs.Nodup := by decide +kernel
theorem s8_187PackedNode42RangeB : (s8_187PackedNode42.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode42Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[42]! s8_187Cuts[42]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode42 4 = true
  decide +kernel
theorem s8_187PackedNode42Links : r78_scalarLinks s8_187Nodes 42 = true := by decide +kernel
theorem s8_187PackedNode42Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode42 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode42Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[42]!.vs.toFinset)
    (hs : s8_187Cuts[42]! < r78_cross s8_187Tab s8_187Nodes[42]!.vs.toFinset y) :
    y ∈ s8_187Nodes[42]!.ys ∨ y ∈ s8_187Nodes[42]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[42]!.vs.toFinset y at hs
  rw [s8_187PackedNode42Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode42.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode42RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode42 hr s8_187PackedNode42Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode42Guard ho hs

end SunDistinctPowers.EightLocal.R78
