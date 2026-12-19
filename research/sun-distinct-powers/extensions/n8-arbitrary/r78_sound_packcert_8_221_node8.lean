import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode8 : ScalarNode := ⟨[1,4,83],[75],[],[(111,7)]⟩
theorem s8_221PackedNode8Eq : s8_221Nodes[8]! = s8_221PackedNode8 := rfl
theorem s8_221PackedNode8Nodup : s8_221PackedNode8.vs.Nodup := by decide +kernel
theorem s8_221PackedNode8RangeB : (s8_221PackedNode8.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode8Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[8]! s8_221Cuts[8]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode8 4 = true
  decide +kernel
theorem s8_221PackedNode8Links : r78_scalarLinks s8_221Nodes 8 = true := by decide +kernel
theorem s8_221PackedNode8Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode8 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode8Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[8]!.vs.toFinset)
    (hs : s8_221Cuts[8]! < r78_cross s8_221Tab s8_221Nodes[8]!.vs.toFinset y) :
    y ∈ s8_221Nodes[8]!.ys ∨ y ∈ s8_221Nodes[8]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[8]!.vs.toFinset y at hs
  rw [s8_221PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode8.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode8 hr s8_221PackedNode8Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode8Guard ho hs

def s8_221PackedNode9 : ScalarNode := ⟨[1,4,139],[],[],[]⟩
theorem s8_221PackedNode9Eq : s8_221Nodes[9]! = s8_221PackedNode9 := rfl
theorem s8_221PackedNode9Nodup : s8_221PackedNode9.vs.Nodup := by decide +kernel
theorem s8_221PackedNode9RangeB : (s8_221PackedNode9.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode9Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[9]! s8_221Cuts[9]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode9 4 = true
  decide +kernel
theorem s8_221PackedNode9Links : r78_scalarLinks s8_221Nodes 9 = true := by decide +kernel
theorem s8_221PackedNode9Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode9 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode9Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[9]!.vs.toFinset)
    (hs : s8_221Cuts[9]! < r78_cross s8_221Tab s8_221Nodes[9]!.vs.toFinset y) :
    y ∈ s8_221Nodes[9]!.ys ∨ y ∈ s8_221Nodes[9]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[9]!.vs.toFinset y at hs
  rw [s8_221PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode9.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode9 hr s8_221PackedNode9Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode9Guard ho hs

def s8_221PackedNode10 : ScalarNode := ⟨[1,4,75,79,150,158],[8,2],[],[]⟩
theorem s8_221PackedNode10Eq : s8_221Nodes[10]! = s8_221PackedNode10 := rfl
theorem s8_221PackedNode10Nodup : s8_221PackedNode10.vs.Nodup := by decide +kernel
theorem s8_221PackedNode10RangeB : (s8_221PackedNode10.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode10Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[10]! s8_221Cuts[10]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode10 8 = true
  decide +kernel
theorem s8_221PackedNode10Links : r78_scalarLinks s8_221Nodes 10 = true := by decide +kernel
theorem s8_221PackedNode10Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode10 8 0 221 = true := by decide +kernel
theorem s8_221PackedNode10Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[10]!.vs.toFinset)
    (hs : s8_221Cuts[10]! < r78_cross s8_221Tab s8_221Nodes[10]!.vs.toFinset y) :
    y ∈ s8_221Nodes[10]!.ys ∨ y ∈ s8_221Nodes[10]!.children.map Prod.fst := by
  change y < 221 at hy
  change 8 < r78_cross s8_221Tab s8_221Nodes[10]!.vs.toFinset y at hs
  rw [s8_221PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode10.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode10 hr s8_221PackedNode10Nodup
      (P:=8) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode10Guard ho hs

def s8_221PackedNode11 : ScalarNode := ⟨[1,4,75,150,158],[8,2,148],[],[(79,10)]⟩
theorem s8_221PackedNode11Eq : s8_221Nodes[11]! = s8_221PackedNode11 := rfl
theorem s8_221PackedNode11Nodup : s8_221PackedNode11.vs.Nodup := by decide +kernel
theorem s8_221PackedNode11RangeB : (s8_221PackedNode11.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode11Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[11]! s8_221Cuts[11]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode11 6 = true
  decide +kernel
theorem s8_221PackedNode11Links : r78_scalarLinks s8_221Nodes 11 = true := by decide +kernel
theorem s8_221PackedNode11Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode11 6 0 221 = true := by decide +kernel
theorem s8_221PackedNode11Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[11]!.vs.toFinset)
    (hs : s8_221Cuts[11]! < r78_cross s8_221Tab s8_221Nodes[11]!.vs.toFinset y) :
    y ∈ s8_221Nodes[11]!.ys ∨ y ∈ s8_221Nodes[11]!.children.map Prod.fst := by
  change y < 221 at hy
  change 6 < r78_cross s8_221Tab s8_221Nodes[11]!.vs.toFinset y at hs
  rw [s8_221PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode11.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode11 hr s8_221PackedNode11Nodup
      (P:=6) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
