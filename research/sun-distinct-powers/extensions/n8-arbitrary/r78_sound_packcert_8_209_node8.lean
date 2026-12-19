import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode8 : ScalarNode := ⟨[1,4,71,142,150],[8,2,140],[],[(75,7)]⟩
theorem s8_209PackedNode8Eq : s8_209Nodes[8]! = s8_209PackedNode8 := rfl
theorem s8_209PackedNode8Nodup : s8_209PackedNode8.vs.Nodup := by decide +kernel
theorem s8_209PackedNode8RangeB : (s8_209PackedNode8.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode8Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[8]! s8_209Cuts[8]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode8 5 = true
  decide +kernel
theorem s8_209PackedNode8Links : r78_scalarLinks s8_209Nodes 8 = true := by decide +kernel
theorem s8_209PackedNode8Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode8 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode8Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[8]!.vs.toFinset)
    (hs : s8_209Cuts[8]! < r78_cross s8_209Tab s8_209Nodes[8]!.vs.toFinset y) :
    y ∈ s8_209Nodes[8]!.ys ∨ y ∈ s8_209Nodes[8]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[8]!.vs.toFinset y at hs
  rw [s8_209PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode8.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode8 hr s8_209PackedNode8Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode8Guard ho hs

def s8_209PackedNode9 : ScalarNode := ⟨[1,4,142,150],[8,75,2],[],[(71,8)]⟩
theorem s8_209PackedNode9Eq : s8_209Nodes[9]! = s8_209PackedNode9 := rfl
theorem s8_209PackedNode9Nodup : s8_209PackedNode9.vs.Nodup := by decide +kernel
theorem s8_209PackedNode9RangeB : (s8_209PackedNode9.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode9Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[9]! s8_209Cuts[9]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode9 5 = true
  decide +kernel
theorem s8_209PackedNode9Links : r78_scalarLinks s8_209Nodes 9 = true := by decide +kernel
theorem s8_209PackedNode9Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode9 5 0 209 = true := by decide +kernel
theorem s8_209PackedNode9Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[9]!.vs.toFinset)
    (hs : s8_209Cuts[9]! < r78_cross s8_209Tab s8_209Nodes[9]!.vs.toFinset y) :
    y ∈ s8_209Nodes[9]!.ys ∨ y ∈ s8_209Nodes[9]!.children.map Prod.fst := by
  change y < 209 at hy
  change 5 < r78_cross s8_209Tab s8_209Nodes[9]!.vs.toFinset y at hs
  rw [s8_209PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode9.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode9 hr s8_209PackedNode9Nodup
      (P:=5) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode9Guard ho hs

def s8_209PackedNode10 : ScalarNode := ⟨[1,4,71,150],[75,8,2,140],[],[(142,8)]⟩
theorem s8_209PackedNode10Eq : s8_209Nodes[10]! = s8_209PackedNode10 := rfl
theorem s8_209PackedNode10Nodup : s8_209PackedNode10.vs.Nodup := by decide +kernel
theorem s8_209PackedNode10RangeB : (s8_209PackedNode10.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode10Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[10]! s8_209Cuts[10]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode10 4 = true
  decide +kernel
theorem s8_209PackedNode10Links : r78_scalarLinks s8_209Nodes 10 = true := by decide +kernel
theorem s8_209PackedNode10Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode10 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode10Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[10]!.vs.toFinset)
    (hs : s8_209Cuts[10]! < r78_cross s8_209Tab s8_209Nodes[10]!.vs.toFinset y) :
    y ∈ s8_209Nodes[10]!.ys ∨ y ∈ s8_209Nodes[10]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[10]!.vs.toFinset y at hs
  rw [s8_209PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode10.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode10 hr s8_209PackedNode10Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode10Guard ho hs

def s8_209PackedNode11 : ScalarNode := ⟨[1,4,150],[8,75,16,3,2],[],[(142,9),(71,10)]⟩
theorem s8_209PackedNode11Eq : s8_209Nodes[11]! = s8_209PackedNode11 := rfl
theorem s8_209PackedNode11Nodup : s8_209PackedNode11.vs.Nodup := by decide +kernel
theorem s8_209PackedNode11RangeB : (s8_209PackedNode11.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode11Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[11]! s8_209Cuts[11]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode11 3 = true
  decide +kernel
theorem s8_209PackedNode11Links : r78_scalarLinks s8_209Nodes 11 = true := by decide +kernel
theorem s8_209PackedNode11Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode11 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode11Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[11]!.vs.toFinset)
    (hs : s8_209Cuts[11]! < r78_cross s8_209Tab s8_209Nodes[11]!.vs.toFinset y) :
    y ∈ s8_209Nodes[11]!.ys ∨ y ∈ s8_209Nodes[11]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[11]!.vs.toFinset y at hs
  rw [s8_209PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode11.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode11 hr s8_209PackedNode11Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
