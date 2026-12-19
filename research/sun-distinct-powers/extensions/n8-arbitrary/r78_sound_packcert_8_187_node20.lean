import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode20 : ScalarNode := ⟨[1,4,126,134],[65,2],[],[]⟩
theorem s8_187PackedNode20Eq : s8_187Nodes[20]! = s8_187PackedNode20 := rfl
theorem s8_187PackedNode20Nodup : s8_187PackedNode20.vs.Nodup := by decide +kernel
theorem s8_187PackedNode20RangeB : (s8_187PackedNode20.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode20Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[20]! s8_187Cuts[20]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode20 5 = true
  decide +kernel
theorem s8_187PackedNode20Links : r78_scalarLinks s8_187Nodes 20 = true := by decide +kernel
theorem s8_187PackedNode20Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode20 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode20Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[20]!.vs.toFinset)
    (hs : s8_187Cuts[20]! < r78_cross s8_187Tab s8_187Nodes[20]!.vs.toFinset y) :
    y ∈ s8_187Nodes[20]!.ys ∨ y ∈ s8_187Nodes[20]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[20]!.vs.toFinset y at hs
  rw [s8_187PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode20.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode20 hr s8_187PackedNode20Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode20Guard ho hs

def s8_187PackedNode21 : ScalarNode := ⟨[1,4,134],[3],[],[(126,20)]⟩
theorem s8_187PackedNode21Eq : s8_187Nodes[21]! = s8_187PackedNode21 := rfl
theorem s8_187PackedNode21Nodup : s8_187PackedNode21.vs.Nodup := by decide +kernel
theorem s8_187PackedNode21RangeB : (s8_187PackedNode21.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode21Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[21]! s8_187Cuts[21]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode21 4 = true
  decide +kernel
theorem s8_187PackedNode21Links : r78_scalarLinks s8_187Nodes 21 = true := by decide +kernel
theorem s8_187PackedNode21Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode21 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode21Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[21]!.vs.toFinset)
    (hs : s8_187Cuts[21]! < r78_cross s8_187Tab s8_187Nodes[21]!.vs.toFinset y) :
    y ∈ s8_187Nodes[21]!.ys ∨ y ∈ s8_187Nodes[21]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[21]!.vs.toFinset y at hs
  rw [s8_187PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode21.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode21 hr s8_187PackedNode21Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode21Guard ho hs

def s8_187PackedNode22 : ScalarNode := ⟨[1,4,63,125,126,156],[94,2],[],[]⟩
theorem s8_187PackedNode22Eq : s8_187Nodes[22]! = s8_187PackedNode22 := rfl
theorem s8_187PackedNode22Nodup : s8_187PackedNode22.vs.Nodup := by decide +kernel
theorem s8_187PackedNode22RangeB : (s8_187PackedNode22.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode22Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[22]! s8_187Cuts[22]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode22 8 = true
  decide +kernel
theorem s8_187PackedNode22Links : r78_scalarLinks s8_187Nodes 22 = true := by decide +kernel
theorem s8_187PackedNode22Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode22 8 0 187 = true := by decide +kernel
theorem s8_187PackedNode22Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[22]!.vs.toFinset)
    (hs : s8_187Cuts[22]! < r78_cross s8_187Tab s8_187Nodes[22]!.vs.toFinset y) :
    y ∈ s8_187Nodes[22]!.ys ∨ y ∈ s8_187Nodes[22]!.children.map Prod.fst := by
  change y < 187 at hy
  change 8 < r78_cross s8_187Tab s8_187Nodes[22]!.vs.toFinset y at hs
  rw [s8_187PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode22.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode22 hr s8_187PackedNode22Nodup
      (P:=8) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode22Guard ho hs

def s8_187PackedNode23 : ScalarNode := ⟨[1,4,63,126,156],[94,2,65],[],[(125,22)]⟩
theorem s8_187PackedNode23Eq : s8_187Nodes[23]! = s8_187PackedNode23 := rfl
theorem s8_187PackedNode23Nodup : s8_187PackedNode23.vs.Nodup := by decide +kernel
theorem s8_187PackedNode23RangeB : (s8_187PackedNode23.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode23Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[23]! s8_187Cuts[23]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode23 6 = true
  decide +kernel
theorem s8_187PackedNode23Links : r78_scalarLinks s8_187Nodes 23 = true := by decide +kernel
theorem s8_187PackedNode23Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode23 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode23Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[23]!.vs.toFinset)
    (hs : s8_187Cuts[23]! < r78_cross s8_187Tab s8_187Nodes[23]!.vs.toFinset y) :
    y ∈ s8_187Nodes[23]!.ys ∨ y ∈ s8_187Nodes[23]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[23]!.vs.toFinset y at hs
  rw [s8_187PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode23.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode23 hr s8_187PackedNode23Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
