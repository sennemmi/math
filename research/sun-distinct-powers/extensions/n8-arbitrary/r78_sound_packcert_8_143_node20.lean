import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode20 : ScalarNode := ⟨[1,3,126],[4],[],[(108,19)]⟩
theorem s8_143PackedNode20Eq : s8_143Nodes[20]! = s8_143PackedNode20 := rfl
theorem s8_143PackedNode20Nodup : s8_143PackedNode20.vs.Nodup := by decide +kernel
theorem s8_143PackedNode20RangeB : (s8_143PackedNode20.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode20Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[20]! s8_143Cuts[20]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode20 4 = true
  decide +kernel
theorem s8_143PackedNode20Links : r78_scalarLinks s8_143Nodes 20 = true := by decide +kernel
theorem s8_143PackedNode20Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode20 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode20Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[20]!.vs.toFinset)
    (hs : s8_143Cuts[20]! < r78_cross s8_143Tab s8_143Nodes[20]!.vs.toFinset y) :
    y ∈ s8_143Nodes[20]!.ys ∨ y ∈ s8_143Nodes[20]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[20]!.vs.toFinset y at hs
  rw [s8_143PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode20.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode20 hr s8_143PackedNode20Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode20Guard ho hs

def s8_143PackedNode21 : ScalarNode := ⟨[1,4,24,48,49,72,96],[2],[],[]⟩
theorem s8_143PackedNode21Eq : s8_143Nodes[21]! = s8_143PackedNode21 := rfl
theorem s8_143PackedNode21Nodup : s8_143PackedNode21.vs.Nodup := by decide +kernel
theorem s8_143PackedNode21RangeB : (s8_143PackedNode21.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode21Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[21]! s8_143Cuts[21]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode21 9 = true
  decide +kernel
theorem s8_143PackedNode21Links : r78_scalarLinks s8_143Nodes 21 = true := by decide +kernel
theorem s8_143PackedNode21Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode21 9 0 143 = true := by decide +kernel
theorem s8_143PackedNode21Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[21]!.vs.toFinset)
    (hs : s8_143Cuts[21]! < r78_cross s8_143Tab s8_143Nodes[21]!.vs.toFinset y) :
    y ∈ s8_143Nodes[21]!.ys ∨ y ∈ s8_143Nodes[21]!.children.map Prod.fst := by
  change y < 143 at hy
  change 9 < r78_cross s8_143Tab s8_143Nodes[21]!.vs.toFinset y at hs
  rw [s8_143PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode21.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode21 hr s8_143PackedNode21Nodup
      (P:=9) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode21Guard ho hs

def s8_143PackedNode22 : ScalarNode := ⟨[1,4,24,49,72,96],[2],[],[(48,21)]⟩
theorem s8_143PackedNode22Eq : s8_143Nodes[22]! = s8_143PackedNode22 := rfl
theorem s8_143PackedNode22Nodup : s8_143PackedNode22.vs.Nodup := by decide +kernel
theorem s8_143PackedNode22RangeB : (s8_143PackedNode22.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode22Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[22]! s8_143Cuts[22]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode22 7 = true
  decide +kernel
theorem s8_143PackedNode22Links : r78_scalarLinks s8_143Nodes 22 = true := by decide +kernel
theorem s8_143PackedNode22Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode22 7 0 143 = true := by decide +kernel
theorem s8_143PackedNode22Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[22]!.vs.toFinset)
    (hs : s8_143Cuts[22]! < r78_cross s8_143Tab s8_143Nodes[22]!.vs.toFinset y) :
    y ∈ s8_143Nodes[22]!.ys ∨ y ∈ s8_143Nodes[22]!.children.map Prod.fst := by
  change y < 143 at hy
  change 7 < r78_cross s8_143Tab s8_143Nodes[22]!.vs.toFinset y at hs
  rw [s8_143PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode22.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode22 hr s8_143PackedNode22Nodup
      (P:=7) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode22Guard ho hs

def s8_143PackedNode23 : ScalarNode := ⟨[1,4,24,72,96],[48,2,36],[],[(49,22)]⟩
theorem s8_143PackedNode23Eq : s8_143Nodes[23]! = s8_143PackedNode23 := rfl
theorem s8_143PackedNode23Nodup : s8_143PackedNode23.vs.Nodup := by decide +kernel
theorem s8_143PackedNode23RangeB : (s8_143PackedNode23.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode23Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[23]! s8_143Cuts[23]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode23 6 = true
  decide +kernel
theorem s8_143PackedNode23Links : r78_scalarLinks s8_143Nodes 23 = true := by decide +kernel
theorem s8_143PackedNode23Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode23 6 0 143 = true := by decide +kernel
theorem s8_143PackedNode23Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[23]!.vs.toFinset)
    (hs : s8_143Cuts[23]! < r78_cross s8_143Tab s8_143Nodes[23]!.vs.toFinset y) :
    y ∈ s8_143Nodes[23]!.ys ∨ y ∈ s8_143Nodes[23]!.children.map Prod.fst := by
  change y < 143 at hy
  change 6 < r78_cross s8_143Tab s8_143Nodes[23]!.vs.toFinset y at hs
  rw [s8_143PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode23.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode23 hr s8_143PackedNode23Nodup
      (P:=6) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
