import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode20 : ScalarNode := ⟨[1,3,8,186],[125,93,6,4],[],[(2,19)]⟩
theorem s8_247PackedNode20Eq : s8_247Nodes[20]! = s8_247PackedNode20 := rfl
theorem s8_247PackedNode20Nodup : s8_247PackedNode20.vs.Nodup := by decide +kernel
theorem s8_247PackedNode20RangeB : (s8_247PackedNode20.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode20Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[20]! s8_247Cuts[20]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode20 5 = true
  decide +kernel
theorem s8_247PackedNode20Links : r78_scalarLinks s8_247Nodes 20 = true := by decide +kernel
theorem s8_247PackedNode20Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode20 5 0 247 = true := by decide +kernel
theorem s8_247PackedNode20Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[20]!.vs.toFinset)
    (hs : s8_247Cuts[20]! < r78_cross s8_247Tab s8_247Nodes[20]!.vs.toFinset y) :
    y ∈ s8_247Nodes[20]!.ys ∨ y ∈ s8_247Nodes[20]!.children.map Prod.fst := by
  change y < 247 at hy
  change 5 < r78_cross s8_247Tab s8_247Nodes[20]!.vs.toFinset y at hs
  rw [s8_247PackedNode20Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode20.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode20RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode20 hr s8_247PackedNode20Nodup
      (P:=5) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode20Guard ho hs

def s8_247PackedNode21 : ScalarNode := ⟨[1,8,186],[2],[],[(93,15),(3,20)]⟩
theorem s8_247PackedNode21Eq : s8_247Nodes[21]! = s8_247PackedNode21 := rfl
theorem s8_247PackedNode21Nodup : s8_247PackedNode21.vs.Nodup := by decide +kernel
theorem s8_247PackedNode21RangeB : (s8_247PackedNode21.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode21Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[21]! s8_247Cuts[21]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode21 4 = true
  decide +kernel
theorem s8_247PackedNode21Links : r78_scalarLinks s8_247Nodes 21 = true := by decide +kernel
theorem s8_247PackedNode21Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode21 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode21Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[21]!.vs.toFinset)
    (hs : s8_247Cuts[21]! < r78_cross s8_247Tab s8_247Nodes[21]!.vs.toFinset y) :
    y ∈ s8_247Nodes[21]!.ys ∨ y ∈ s8_247Nodes[21]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[21]!.vs.toFinset y at hs
  rw [s8_247PackedNode21Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode21.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode21RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode21 hr s8_247PackedNode21Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode21Guard ho hs

def s8_247PackedNode22 : ScalarNode := ⟨[1,71,187],[],[],[]⟩
theorem s8_247PackedNode22Eq : s8_247Nodes[22]! = s8_247PackedNode22 := rfl
theorem s8_247PackedNode22Nodup : s8_247PackedNode22.vs.Nodup := by decide +kernel
theorem s8_247PackedNode22RangeB : (s8_247PackedNode22.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode22Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[22]! s8_247Cuts[22]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode22 4 = true
  decide +kernel
theorem s8_247PackedNode22Links : r78_scalarLinks s8_247Nodes 22 = true := by decide +kernel
theorem s8_247PackedNode22Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode22 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode22Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[22]!.vs.toFinset)
    (hs : s8_247Cuts[22]! < r78_cross s8_247Tab s8_247Nodes[22]!.vs.toFinset y) :
    y ∈ s8_247Nodes[22]!.ys ∨ y ∈ s8_247Nodes[22]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[22]!.vs.toFinset y at hs
  rw [s8_247PackedNode22Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode22.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode22RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode22 hr s8_247PackedNode22Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode22Guard ho hs

def s8_247PackedNode23 : ScalarNode := ⟨[1,71,217],[],[],[]⟩
theorem s8_247PackedNode23Eq : s8_247Nodes[23]! = s8_247PackedNode23 := rfl
theorem s8_247PackedNode23Nodup : s8_247PackedNode23.vs.Nodup := by decide +kernel
theorem s8_247PackedNode23RangeB : (s8_247PackedNode23.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode23Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[23]! s8_247Cuts[23]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode23 4 = true
  decide +kernel
theorem s8_247PackedNode23Links : r78_scalarLinks s8_247Nodes 23 = true := by decide +kernel
theorem s8_247PackedNode23Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode23 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode23Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[23]!.vs.toFinset)
    (hs : s8_247Cuts[23]! < r78_cross s8_247Tab s8_247Nodes[23]!.vs.toFinset y) :
    y ∈ s8_247Nodes[23]!.ys ∨ y ∈ s8_247Nodes[23]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[23]!.vs.toFinset y at hs
  rw [s8_247PackedNode23Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode23.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode23RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode23 hr s8_247PackedNode23Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode23Guard ho hs

end SunDistinctPowers.EightLocal.R78
