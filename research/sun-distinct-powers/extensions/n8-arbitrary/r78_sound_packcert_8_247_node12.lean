import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode12 : ScalarNode := ⟨[1,6,36],[],[],[]⟩
theorem s8_247PackedNode12Eq : s8_247Nodes[12]! = s8_247PackedNode12 := rfl
theorem s8_247PackedNode12Nodup : s8_247PackedNode12.vs.Nodup := by decide +kernel
theorem s8_247PackedNode12RangeB : (s8_247PackedNode12.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode12Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[12]! s8_247Cuts[12]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode12 4 = true
  decide +kernel
theorem s8_247PackedNode12Links : r78_scalarLinks s8_247Nodes 12 = true := by decide +kernel
theorem s8_247PackedNode12Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode12 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode12Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[12]!.vs.toFinset)
    (hs : s8_247Cuts[12]! < r78_cross s8_247Tab s8_247Nodes[12]!.vs.toFinset y) :
    y ∈ s8_247Nodes[12]!.ys ∨ y ∈ s8_247Nodes[12]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[12]!.vs.toFinset y at hs
  rw [s8_247PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode12.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode12 hr s8_247PackedNode12Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode12Guard ho hs

def s8_247PackedNode13 : ScalarNode := ⟨[1,6,42],[125,4,3,2],[],[]⟩
theorem s8_247PackedNode13Eq : s8_247Nodes[13]! = s8_247PackedNode13 := rfl
theorem s8_247PackedNode13Nodup : s8_247PackedNode13.vs.Nodup := by decide +kernel
theorem s8_247PackedNode13RangeB : (s8_247PackedNode13.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode13Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[13]! s8_247Cuts[13]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode13 3 = true
  decide +kernel
theorem s8_247PackedNode13Links : r78_scalarLinks s8_247Nodes 13 = true := by decide +kernel
theorem s8_247PackedNode13Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode13 3 0 247 = true := by decide +kernel
theorem s8_247PackedNode13Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[13]!.vs.toFinset)
    (hs : s8_247Cuts[13]! < r78_cross s8_247Tab s8_247Nodes[13]!.vs.toFinset y) :
    y ∈ s8_247Nodes[13]!.ys ∨ y ∈ s8_247Nodes[13]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s8_247Tab s8_247Nodes[13]!.vs.toFinset y at hs
  rw [s8_247PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode13.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode13 hr s8_247PackedNode13Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode13Guard ho hs

def s8_247PackedNode14 : ScalarNode := ⟨[1,6,106],[125,4,3,2],[],[]⟩
theorem s8_247PackedNode14Eq : s8_247Nodes[14]! = s8_247PackedNode14 := rfl
theorem s8_247PackedNode14Nodup : s8_247PackedNode14.vs.Nodup := by decide +kernel
theorem s8_247PackedNode14RangeB : (s8_247PackedNode14.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode14Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[14]! s8_247Cuts[14]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode14 3 = true
  decide +kernel
theorem s8_247PackedNode14Links : r78_scalarLinks s8_247Nodes 14 = true := by decide +kernel
theorem s8_247PackedNode14Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode14 3 0 247 = true := by decide +kernel
theorem s8_247PackedNode14Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[14]!.vs.toFinset)
    (hs : s8_247Cuts[14]! < r78_cross s8_247Tab s8_247Nodes[14]!.vs.toFinset y) :
    y ∈ s8_247Nodes[14]!.ys ∨ y ∈ s8_247Nodes[14]!.children.map Prod.fst := by
  change y < 247 at hy
  change 3 < r78_cross s8_247Tab s8_247Nodes[14]!.vs.toFinset y at hs
  rw [s8_247PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode14.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode14 hr s8_247PackedNode14Nodup
      (P:=3) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode14Guard ho hs

def s8_247PackedNode15 : ScalarNode := ⟨[1,8,93,186],[],[],[]⟩
theorem s8_247PackedNode15Eq : s8_247Nodes[15]! = s8_247PackedNode15 := rfl
theorem s8_247PackedNode15Nodup : s8_247PackedNode15.vs.Nodup := by decide +kernel
theorem s8_247PackedNode15RangeB : (s8_247PackedNode15.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode15Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[15]! s8_247Cuts[15]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode15 6 = true
  decide +kernel
theorem s8_247PackedNode15Links : r78_scalarLinks s8_247Nodes 15 = true := by decide +kernel
theorem s8_247PackedNode15Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode15 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode15Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[15]!.vs.toFinset)
    (hs : s8_247Cuts[15]! < r78_cross s8_247Tab s8_247Nodes[15]!.vs.toFinset y) :
    y ∈ s8_247Nodes[15]!.ys ∨ y ∈ s8_247Nodes[15]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[15]!.vs.toFinset y at hs
  rw [s8_247PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode15.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode15 hr s8_247PackedNode15Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
