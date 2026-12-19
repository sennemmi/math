import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode20 : ScalarNode := ⟨[1,8,32,64],[],[],[(190,18)]⟩
theorem s8_253PackedNode20Eq : s8_253Nodes[20]! = s8_253PackedNode20 := rfl
theorem s8_253PackedNode20Nodup : s8_253PackedNode20.vs.Nodup := by decide +kernel
theorem s8_253PackedNode20RangeB : (s8_253PackedNode20.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode20Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[20]! s8_253Cuts[20]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode20 6 = true
  decide +kernel
theorem s8_253PackedNode20Links : r78_scalarLinks s8_253Nodes 20 = true := by decide +kernel
theorem s8_253PackedNode20Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode20 6 0 253 = true := by decide +kernel
theorem s8_253PackedNode20Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[20]!.vs.toFinset)
    (hs : s8_253Cuts[20]! < r78_cross s8_253Tab s8_253Nodes[20]!.vs.toFinset y) :
    y ∈ s8_253Nodes[20]!.ys ∨ y ∈ s8_253Nodes[20]!.children.map Prod.fst := by
  change y < 253 at hy
  change 6 < r78_cross s8_253Tab s8_253Nodes[20]!.vs.toFinset y at hs
  rw [s8_253PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode20.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode20 hr s8_253PackedNode20Nodup
      (P:=6) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode20Guard ho hs

def s8_253PackedNode21 : ScalarNode := ⟨[1,2,3,8,64,128],[6],[],[]⟩
theorem s8_253PackedNode21Eq : s8_253Nodes[21]! = s8_253PackedNode21 := rfl
theorem s8_253PackedNode21Nodup : s8_253PackedNode21.vs.Nodup := by decide +kernel
theorem s8_253PackedNode21RangeB : (s8_253PackedNode21.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode21Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[21]! s8_253Cuts[21]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode21 9 = true
  decide +kernel
theorem s8_253PackedNode21Links : r78_scalarLinks s8_253Nodes 21 = true := by decide +kernel
theorem s8_253PackedNode21Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode21 9 0 253 = true := by decide +kernel
theorem s8_253PackedNode21Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[21]!.vs.toFinset)
    (hs : s8_253Cuts[21]! < r78_cross s8_253Tab s8_253Nodes[21]!.vs.toFinset y) :
    y ∈ s8_253Nodes[21]!.ys ∨ y ∈ s8_253Nodes[21]!.children.map Prod.fst := by
  change y < 253 at hy
  change 9 < r78_cross s8_253Tab s8_253Nodes[21]!.vs.toFinset y at hs
  rw [s8_253PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode21.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode21 hr s8_253PackedNode21Nodup
      (P:=9) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode21Guard ho hs

def s8_253PackedNode22 : ScalarNode := ⟨[1,2,3,8,64],[6,4,127],[],[(128,21)]⟩
theorem s8_253PackedNode22Eq : s8_253Nodes[22]! = s8_253PackedNode22 := rfl
theorem s8_253PackedNode22Nodup : s8_253PackedNode22.vs.Nodup := by decide +kernel
theorem s8_253PackedNode22RangeB : (s8_253PackedNode22.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode22Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[22]! s8_253Cuts[22]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode22 6 = true
  decide +kernel
theorem s8_253PackedNode22Links : r78_scalarLinks s8_253Nodes 22 = true := by decide +kernel
theorem s8_253PackedNode22Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode22 6 0 253 = true := by decide +kernel
theorem s8_253PackedNode22Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[22]!.vs.toFinset)
    (hs : s8_253Cuts[22]! < r78_cross s8_253Tab s8_253Nodes[22]!.vs.toFinset y) :
    y ∈ s8_253Nodes[22]!.ys ∨ y ∈ s8_253Nodes[22]!.children.map Prod.fst := by
  change y < 253 at hy
  change 6 < r78_cross s8_253Tab s8_253Nodes[22]!.vs.toFinset y at hs
  rw [s8_253PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode22.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode22 hr s8_253PackedNode22Nodup
      (P:=6) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode22Guard ho hs

def s8_253PackedNode23 : ScalarNode := ⟨[1,3,8,64],[128,32,6,4],[],[(2,22)]⟩
theorem s8_253PackedNode23Eq : s8_253Nodes[23]! = s8_253PackedNode23 := rfl
theorem s8_253PackedNode23Nodup : s8_253PackedNode23.vs.Nodup := by decide +kernel
theorem s8_253PackedNode23RangeB : (s8_253PackedNode23.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode23Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[23]! s8_253Cuts[23]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode23 5 = true
  decide +kernel
theorem s8_253PackedNode23Links : r78_scalarLinks s8_253Nodes 23 = true := by decide +kernel
theorem s8_253PackedNode23Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode23 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode23Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[23]!.vs.toFinset)
    (hs : s8_253Cuts[23]! < r78_cross s8_253Tab s8_253Nodes[23]!.vs.toFinset y) :
    y ∈ s8_253Nodes[23]!.ys ∨ y ∈ s8_253Nodes[23]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[23]!.vs.toFinset y at hs
  rw [s8_253PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode23.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode23 hr s8_253PackedNode23Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
