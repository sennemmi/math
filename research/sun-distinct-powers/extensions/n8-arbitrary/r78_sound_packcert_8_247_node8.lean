import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode8 : ScalarNode := ⟨[1,4,8,85,93,170],[166],[],[]⟩
theorem s8_247PackedNode8Eq : s8_247Nodes[8]! = s8_247PackedNode8 := rfl
theorem s8_247PackedNode8Nodup : s8_247PackedNode8.vs.Nodup := by decide +kernel
theorem s8_247PackedNode8RangeB : (s8_247PackedNode8.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode8Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[8]! s8_247Cuts[8]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode8 9 = true
  decide +kernel
theorem s8_247PackedNode8Links : r78_scalarLinks s8_247Nodes 8 = true := by decide +kernel
theorem s8_247PackedNode8Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode8 9 0 247 = true := by decide +kernel
theorem s8_247PackedNode8Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[8]!.vs.toFinset)
    (hs : s8_247Cuts[8]! < r78_cross s8_247Tab s8_247Nodes[8]!.vs.toFinset y) :
    y ∈ s8_247Nodes[8]!.ys ∨ y ∈ s8_247Nodes[8]!.children.map Prod.fst := by
  change y < 247 at hy
  change 9 < r78_cross s8_247Tab s8_247Nodes[8]!.vs.toFinset y at hs
  rw [s8_247PackedNode8Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode8.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode8RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode8 hr s8_247PackedNode8Nodup
      (P:=9) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode8Guard ho hs

def s8_247PackedNode9 : ScalarNode := ⟨[1,4,8,85,93],[166,2,16],[],[(170,8)]⟩
theorem s8_247PackedNode9Eq : s8_247Nodes[9]! = s8_247PackedNode9 := rfl
theorem s8_247PackedNode9Nodup : s8_247PackedNode9.vs.Nodup := by decide +kernel
theorem s8_247PackedNode9RangeB : (s8_247PackedNode9.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode9Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[9]! s8_247Cuts[9]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode9 6 = true
  decide +kernel
theorem s8_247PackedNode9Links : r78_scalarLinks s8_247Nodes 9 = true := by decide +kernel
theorem s8_247PackedNode9Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode9 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode9Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[9]!.vs.toFinset)
    (hs : s8_247Cuts[9]! < r78_cross s8_247Tab s8_247Nodes[9]!.vs.toFinset y) :
    y ∈ s8_247Nodes[9]!.ys ∨ y ∈ s8_247Nodes[9]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[9]!.vs.toFinset y at hs
  rw [s8_247PackedNode9Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode9.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode9RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode9 hr s8_247PackedNode9Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode9Guard ho hs

def s8_247PackedNode10 : ScalarNode := ⟨[1,4,8,93],[],[],[(85,9)]⟩
theorem s8_247PackedNode10Eq : s8_247Nodes[10]! = s8_247PackedNode10 := rfl
theorem s8_247PackedNode10Nodup : s8_247PackedNode10.vs.Nodup := by decide +kernel
theorem s8_247PackedNode10RangeB : (s8_247PackedNode10.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode10Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[10]! s8_247Cuts[10]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode10 6 = true
  decide +kernel
theorem s8_247PackedNode10Links : r78_scalarLinks s8_247Nodes 10 = true := by decide +kernel
theorem s8_247PackedNode10Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode10 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode10Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[10]!.vs.toFinset)
    (hs : s8_247Cuts[10]! < r78_cross s8_247Tab s8_247Nodes[10]!.vs.toFinset y) :
    y ∈ s8_247Nodes[10]!.ys ∨ y ∈ s8_247Nodes[10]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[10]!.vs.toFinset y at hs
  rw [s8_247PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode10.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode10RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode10 hr s8_247PackedNode10Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode10Guard ho hs

def s8_247PackedNode11 : ScalarNode := ⟨[1,4,93],[3],[],[(166,2),(125,5),(124,6),(85,7),(8,10)]⟩
theorem s8_247PackedNode11Eq : s8_247Nodes[11]! = s8_247PackedNode11 := rfl
theorem s8_247PackedNode11Nodup : s8_247PackedNode11.vs.Nodup := by decide +kernel
theorem s8_247PackedNode11RangeB : (s8_247PackedNode11.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode11Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[11]! s8_247Cuts[11]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode11 4 = true
  decide +kernel
theorem s8_247PackedNode11Links : r78_scalarLinks s8_247Nodes 11 = true := by decide +kernel
theorem s8_247PackedNode11Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode11 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode11Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[11]!.vs.toFinset)
    (hs : s8_247Cuts[11]! < r78_cross s8_247Tab s8_247Nodes[11]!.vs.toFinset y) :
    y ∈ s8_247Nodes[11]!.ys ∨ y ∈ s8_247Nodes[11]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[11]!.vs.toFinset y at hs
  rw [s8_247PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode11.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode11RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode11 hr s8_247PackedNode11Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
