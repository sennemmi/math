import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode20 : ScalarNode := ⟨[1,7,32],[],[],[]⟩
theorem s8_221PackedNode20Eq : s8_221Nodes[20]! = s8_221PackedNode20 := rfl
theorem s8_221PackedNode20Nodup : s8_221PackedNode20.vs.Nodup := by decide +kernel
theorem s8_221PackedNode20RangeB : (s8_221PackedNode20.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode20Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[20]! s8_221Cuts[20]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode20 4 = true
  decide +kernel
theorem s8_221PackedNode20Links : r78_scalarLinks s8_221Nodes 20 = true := by decide +kernel
theorem s8_221PackedNode20Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode20 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode20Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[20]!.vs.toFinset)
    (hs : s8_221Cuts[20]! < r78_cross s8_221Tab s8_221Nodes[20]!.vs.toFinset y) :
    y ∈ s8_221Nodes[20]!.ys ∨ y ∈ s8_221Nodes[20]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[20]!.vs.toFinset y at hs
  rw [s8_221PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode20.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode20 hr s8_221PackedNode20Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode20Guard ho hs

def s8_221PackedNode21 : ScalarNode := ⟨[1,7,45],[],[],[]⟩
theorem s8_221PackedNode21Eq : s8_221Nodes[21]! = s8_221PackedNode21 := rfl
theorem s8_221PackedNode21Nodup : s8_221PackedNode21.vs.Nodup := by decide +kernel
theorem s8_221PackedNode21RangeB : (s8_221PackedNode21.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode21Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[21]! s8_221Cuts[21]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode21 4 = true
  decide +kernel
theorem s8_221PackedNode21Links : r78_scalarLinks s8_221Nodes 21 = true := by decide +kernel
theorem s8_221PackedNode21Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode21 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode21Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[21]!.vs.toFinset)
    (hs : s8_221Cuts[21]! < r78_cross s8_221Tab s8_221Nodes[21]!.vs.toFinset y) :
    y ∈ s8_221Nodes[21]!.ys ∨ y ∈ s8_221Nodes[21]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[21]!.vs.toFinset y at hs
  rw [s8_221PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode21.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode21 hr s8_221PackedNode21Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode21Guard ho hs

def s8_221PackedNode22 : ScalarNode := ⟨[1,7,28,56,111,166],[83],[],[]⟩
theorem s8_221PackedNode22Eq : s8_221Nodes[22]! = s8_221PackedNode22 := rfl
theorem s8_221PackedNode22Nodup : s8_221PackedNode22.vs.Nodup := by decide +kernel
theorem s8_221PackedNode22RangeB : (s8_221PackedNode22.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode22Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[22]! s8_221Cuts[22]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode22 9 = true
  decide +kernel
theorem s8_221PackedNode22Links : r78_scalarLinks s8_221Nodes 22 = true := by decide +kernel
theorem s8_221PackedNode22Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode22 9 0 221 = true := by decide +kernel
theorem s8_221PackedNode22Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[22]!.vs.toFinset)
    (hs : s8_221Cuts[22]! < r78_cross s8_221Tab s8_221Nodes[22]!.vs.toFinset y) :
    y ∈ s8_221Nodes[22]!.ys ∨ y ∈ s8_221Nodes[22]!.children.map Prod.fst := by
  change y < 221 at hy
  change 9 < r78_cross s8_221Tab s8_221Nodes[22]!.vs.toFinset y at hs
  rw [s8_221PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode22.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode22 hr s8_221PackedNode22Nodup
      (P:=9) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode22Guard ho hs

def s8_221PackedNode23 : ScalarNode := ⟨[1,7,28,56,166],[83,14,112],[],[(111,22)]⟩
theorem s8_221PackedNode23Eq : s8_221Nodes[23]! = s8_221PackedNode23 := rfl
theorem s8_221PackedNode23Nodup : s8_221PackedNode23.vs.Nodup := by decide +kernel
theorem s8_221PackedNode23RangeB : (s8_221PackedNode23.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode23Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[23]! s8_221Cuts[23]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode23 6 = true
  decide +kernel
theorem s8_221PackedNode23Links : r78_scalarLinks s8_221Nodes 23 = true := by decide +kernel
theorem s8_221PackedNode23Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode23 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode23Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[23]!.vs.toFinset)
    (hs : s8_221Cuts[23]! < r78_cross s8_221Tab s8_221Nodes[23]!.vs.toFinset y) :
    y ∈ s8_221Nodes[23]!.ys ∨ y ∈ s8_221Nodes[23]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[23]!.vs.toFinset y at hs
  rw [s8_221PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode23.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode23 hr s8_221PackedNode23Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
