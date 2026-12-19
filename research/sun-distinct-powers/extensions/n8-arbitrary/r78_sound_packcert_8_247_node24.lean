import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode24 : ScalarNode := ⟨[1,107,127],[],[],[]⟩
theorem s8_247PackedNode24Eq : s8_247Nodes[24]! = s8_247PackedNode24 := rfl
theorem s8_247PackedNode24Nodup : s8_247PackedNode24.vs.Nodup := by decide +kernel
theorem s8_247PackedNode24RangeB : (s8_247PackedNode24.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode24Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[24]! s8_247Cuts[24]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode24 4 = true
  decide +kernel
theorem s8_247PackedNode24Links : r78_scalarLinks s8_247Nodes 24 = true := by decide +kernel
theorem s8_247PackedNode24Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode24 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode24Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[24]!.vs.toFinset)
    (hs : s8_247Cuts[24]! < r78_cross s8_247Tab s8_247Nodes[24]!.vs.toFinset y) :
    y ∈ s8_247Nodes[24]!.ys ∨ y ∈ s8_247Nodes[24]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[24]!.vs.toFinset y at hs
  rw [s8_247PackedNode24Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode24.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode24RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode24 hr s8_247PackedNode24Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode24Guard ho hs

def s8_247PackedNode25 : ScalarNode := ⟨[1,107,207],[],[],[]⟩
theorem s8_247PackedNode25Eq : s8_247Nodes[25]! = s8_247PackedNode25 := rfl
theorem s8_247PackedNode25Nodup : s8_247PackedNode25.vs.Nodup := by decide +kernel
theorem s8_247PackedNode25RangeB : (s8_247PackedNode25.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode25Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[25]! s8_247Cuts[25]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode25 4 = true
  decide +kernel
theorem s8_247PackedNode25Links : r78_scalarLinks s8_247Nodes 25 = true := by decide +kernel
theorem s8_247PackedNode25Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode25 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode25Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[25]!.vs.toFinset)
    (hs : s8_247Cuts[25]! < r78_cross s8_247Tab s8_247Nodes[25]!.vs.toFinset y) :
    y ∈ s8_247Nodes[25]!.ys ∨ y ∈ s8_247Nodes[25]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[25]!.vs.toFinset y at hs
  rw [s8_247PackedNode25Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode25.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode25RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode25 hr s8_247PackedNode25Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode25Guard ho hs

def s8_247PackedNode26 : ScalarNode := ⟨[1,142,187],[],[],[]⟩
theorem s8_247PackedNode26Eq : s8_247Nodes[26]! = s8_247PackedNode26 := rfl
theorem s8_247PackedNode26Nodup : s8_247PackedNode26.vs.Nodup := by decide +kernel
theorem s8_247PackedNode26RangeB : (s8_247PackedNode26.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode26Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[26]! s8_247Cuts[26]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode26 4 = true
  decide +kernel
theorem s8_247PackedNode26Links : r78_scalarLinks s8_247Nodes 26 = true := by decide +kernel
theorem s8_247PackedNode26Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode26 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode26Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[26]!.vs.toFinset)
    (hs : s8_247Cuts[26]! < r78_cross s8_247Tab s8_247Nodes[26]!.vs.toFinset y) :
    y ∈ s8_247Nodes[26]!.ys ∨ y ∈ s8_247Nodes[26]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[26]!.vs.toFinset y at hs
  rw [s8_247PackedNode26Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode26.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode26RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode26 hr s8_247PackedNode26Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode26Guard ho hs

end SunDistinctPowers.EightLocal.R78
