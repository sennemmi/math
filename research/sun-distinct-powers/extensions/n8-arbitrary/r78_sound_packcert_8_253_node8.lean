import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode8 : ScalarNode := ⟨[1,4,95,170],[174,127,8,2],[],[(87,7)]⟩
theorem s8_253PackedNode8Eq : s8_253Nodes[8]! = s8_253PackedNode8 := rfl
theorem s8_253PackedNode8Nodup : s8_253PackedNode8.vs.Nodup := by decide +kernel
theorem s8_253PackedNode8RangeB : (s8_253PackedNode8.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode8Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[8]! s8_253Cuts[8]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode8 5 = true
  decide +kernel
theorem s8_253PackedNode8Links : r78_scalarLinks s8_253Nodes 8 = true := by decide +kernel
theorem s8_253PackedNode8Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode8 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode8Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[8]!.vs.toFinset)
    (hs : s8_253Cuts[8]! < r78_cross s8_253Tab s8_253Nodes[8]!.vs.toFinset y) :
    y ∈ s8_253Nodes[8]!.ys ∨ y ∈ s8_253Nodes[8]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[8]!.vs.toFinset y at hs
  rw [s8_253PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode8.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode8 hr s8_253PackedNode8Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode8Guard ho hs

def s8_253PackedNode9 : ScalarNode := ⟨[1,4,95,127],[190,170,32,2],[],[]⟩
theorem s8_253PackedNode9Eq : s8_253Nodes[9]! = s8_253PackedNode9 := rfl
theorem s8_253PackedNode9Nodup : s8_253PackedNode9.vs.Nodup := by decide +kernel
theorem s8_253PackedNode9RangeB : (s8_253PackedNode9.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode9Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[9]! s8_253Cuts[9]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode9 5 = true
  decide +kernel
theorem s8_253PackedNode9Links : r78_scalarLinks s8_253Nodes 9 = true := by decide +kernel
theorem s8_253PackedNode9Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode9 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode9Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[9]!.vs.toFinset)
    (hs : s8_253Cuts[9]! < r78_cross s8_253Tab s8_253Nodes[9]!.vs.toFinset y) :
    y ∈ s8_253Nodes[9]!.ys ∨ y ∈ s8_253Nodes[9]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[9]!.vs.toFinset y at hs
  rw [s8_253PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode9.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode9 hr s8_253PackedNode9Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode9Guard ho hs

def s8_253PackedNode10 : ScalarNode := ⟨[1,4,87,95],[8,174,2],[],[(170,7)]⟩
theorem s8_253PackedNode10Eq : s8_253Nodes[10]! = s8_253PackedNode10 := rfl
theorem s8_253PackedNode10Nodup : s8_253PackedNode10.vs.Nodup := by decide +kernel
theorem s8_253PackedNode10RangeB : (s8_253PackedNode10.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode10Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[10]! s8_253Cuts[10]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode10 5 = true
  decide +kernel
theorem s8_253PackedNode10Links : r78_scalarLinks s8_253Nodes 10 = true := by decide +kernel
theorem s8_253PackedNode10Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode10 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode10Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[10]!.vs.toFinset)
    (hs : s8_253Cuts[10]! < r78_cross s8_253Tab s8_253Nodes[10]!.vs.toFinset y) :
    y ∈ s8_253Nodes[10]!.ys ∨ y ∈ s8_253Nodes[10]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[10]!.vs.toFinset y at hs
  rw [s8_253PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode10.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode10 hr s8_253PackedNode10Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode10Guard ho hs

def s8_253PackedNode11 : ScalarNode := ⟨[1,4,95],[8],[],[(170,8),(127,9),(87,10)]⟩
theorem s8_253PackedNode11Eq : s8_253Nodes[11]! = s8_253PackedNode11 := rfl
theorem s8_253PackedNode11Nodup : s8_253PackedNode11.vs.Nodup := by decide +kernel
theorem s8_253PackedNode11RangeB : (s8_253PackedNode11.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode11Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[11]! s8_253Cuts[11]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode11 4 = true
  decide +kernel
theorem s8_253PackedNode11Links : r78_scalarLinks s8_253Nodes 11 = true := by decide +kernel
theorem s8_253PackedNode11Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode11 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode11Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[11]!.vs.toFinset)
    (hs : s8_253Cuts[11]! < r78_cross s8_253Tab s8_253Nodes[11]!.vs.toFinset y) :
    y ∈ s8_253Nodes[11]!.ys ∨ y ∈ s8_253Nodes[11]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[11]!.vs.toFinset y at hs
  rw [s8_253PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode11.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode11 hr s8_253PackedNode11Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
