import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode20 : ScalarNode := ⟨[1,7,158],[79],[],[]⟩
theorem s8_209PackedNode20Eq : s8_209Nodes[20]! = s8_209PackedNode20 := rfl
theorem s8_209PackedNode20Nodup : s8_209PackedNode20.vs.Nodup := by decide +kernel
theorem s8_209PackedNode20RangeB : (s8_209PackedNode20.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode20Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[20]! s8_209Cuts[20]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode20 4 = true
  decide +kernel
theorem s8_209PackedNode20Links : r78_scalarLinks s8_209Nodes 20 = true := by decide +kernel
theorem s8_209PackedNode20Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode20 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode20Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[20]!.vs.toFinset)
    (hs : s8_209Cuts[20]! < r78_cross s8_209Tab s8_209Nodes[20]!.vs.toFinset y) :
    y ∈ s8_209Nodes[20]!.ys ∨ y ∈ s8_209Nodes[20]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[20]!.vs.toFinset y at hs
  rw [s8_209PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode20.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode20 hr s8_209PackedNode20Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode20Guard ho hs

def s8_209PackedNode21 : ScalarNode := ⟨[1,7,180],[],[],[]⟩
theorem s8_209PackedNode21Eq : s8_209Nodes[21]! = s8_209PackedNode21 := rfl
theorem s8_209PackedNode21Nodup : s8_209PackedNode21.vs.Nodup := by decide +kernel
theorem s8_209PackedNode21RangeB : (s8_209PackedNode21.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode21Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[21]! s8_209Cuts[21]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode21 4 = true
  decide +kernel
theorem s8_209PackedNode21Links : r78_scalarLinks s8_209Nodes 21 = true := by decide +kernel
theorem s8_209PackedNode21Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode21 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode21Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[21]!.vs.toFinset)
    (hs : s8_209Cuts[21]! < r78_cross s8_209Tab s8_209Nodes[21]!.vs.toFinset y) :
    y ∈ s8_209Nodes[21]!.ys ∨ y ∈ s8_209Nodes[21]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[21]!.vs.toFinset y at hs
  rw [s8_209PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode21.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode21 hr s8_209PackedNode21Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode21Guard ho hs

def s8_209PackedNode22 : ScalarNode := ⟨[1,2,3,8,53,106],[6],[],[]⟩
theorem s8_209PackedNode22Eq : s8_209Nodes[22]! = s8_209PackedNode22 := rfl
theorem s8_209PackedNode22Nodup : s8_209PackedNode22.vs.Nodup := by decide +kernel
theorem s8_209PackedNode22RangeB : (s8_209PackedNode22.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode22Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[22]! s8_209Cuts[22]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode22 9 = true
  decide +kernel
theorem s8_209PackedNode22Links : r78_scalarLinks s8_209Nodes 22 = true := by decide +kernel
theorem s8_209PackedNode22Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode22 9 0 209 = true := by decide +kernel
theorem s8_209PackedNode22Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[22]!.vs.toFinset)
    (hs : s8_209Cuts[22]! < r78_cross s8_209Tab s8_209Nodes[22]!.vs.toFinset y) :
    y ∈ s8_209Nodes[22]!.ys ∨ y ∈ s8_209Nodes[22]!.children.map Prod.fst := by
  change y < 209 at hy
  change 9 < r78_cross s8_209Tab s8_209Nodes[22]!.vs.toFinset y at hs
  rw [s8_209PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode22.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode22 hr s8_209PackedNode22Nodup
      (P:=9) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode22Guard ho hs

def s8_209PackedNode23 : ScalarNode := ⟨[1,2,3,8,53],[6,4,105],[],[(106,22)]⟩
theorem s8_209PackedNode23Eq : s8_209Nodes[23]! = s8_209PackedNode23 := rfl
theorem s8_209PackedNode23Nodup : s8_209PackedNode23.vs.Nodup := by decide +kernel
theorem s8_209PackedNode23RangeB : (s8_209PackedNode23.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode23Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[23]! s8_209Cuts[23]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode23 5 = true
  decide +kernel
theorem s8_209PackedNode23Links : r78_scalarLinks s8_209Nodes 23 = true := by decide +kernel
theorem s8_209PackedNode23Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode23 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode23Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[23]!.vs.toFinset)
    (hs : s8_209Cuts[23]! < r78_cross s8_209Tab s8_209Nodes[23]!.vs.toFinset y) :
    y ∈ s8_209Nodes[23]!.ys ∨ y ∈ s8_209Nodes[23]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[23]!.vs.toFinset y at hs
  rw [s8_209PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode23.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode23 hr s8_209PackedNode23Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
