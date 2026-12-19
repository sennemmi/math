import r78_sound_packcert_8_247_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_247PackedNode16 : ScalarNode := ⟨[1,8,85,93],[186,170,166,2],[],[(4,9)]⟩
theorem s8_247PackedNode16Eq : s8_247Nodes[16]! = s8_247PackedNode16 := rfl
theorem s8_247PackedNode16Nodup : s8_247PackedNode16.vs.Nodup := by decide +kernel
theorem s8_247PackedNode16RangeB : (s8_247PackedNode16.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode16Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[16]! s8_247Cuts[16]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode16 5 = true
  decide +kernel
theorem s8_247PackedNode16Links : r78_scalarLinks s8_247Nodes 16 = true := by decide +kernel
theorem s8_247PackedNode16Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode16 5 0 247 = true := by decide +kernel
theorem s8_247PackedNode16Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[16]!.vs.toFinset)
    (hs : s8_247Cuts[16]! < r78_cross s8_247Tab s8_247Nodes[16]!.vs.toFinset y) :
    y ∈ s8_247Nodes[16]!.ys ∨ y ∈ s8_247Nodes[16]!.children.map Prod.fst := by
  change y < 247 at hy
  change 5 < r78_cross s8_247Tab s8_247Nodes[16]!.vs.toFinset y at hs
  rw [s8_247PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode16.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode16 hr s8_247PackedNode16Nodup
      (P:=5) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode16Guard ho hs

def s8_247PackedNode17 : ScalarNode := ⟨[1,8,93],[4],[],[(186,15),(85,16)]⟩
theorem s8_247PackedNode17Eq : s8_247Nodes[17]! = s8_247PackedNode17 := rfl
theorem s8_247PackedNode17Nodup : s8_247PackedNode17.vs.Nodup := by decide +kernel
theorem s8_247PackedNode17RangeB : (s8_247PackedNode17.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode17Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[17]! s8_247Cuts[17]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode17 4 = true
  decide +kernel
theorem s8_247PackedNode17Links : r78_scalarLinks s8_247Nodes 17 = true := by decide +kernel
theorem s8_247PackedNode17Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode17 4 0 247 = true := by decide +kernel
theorem s8_247PackedNode17Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[17]!.vs.toFinset)
    (hs : s8_247Cuts[17]! < r78_cross s8_247Tab s8_247Nodes[17]!.vs.toFinset y) :
    y ∈ s8_247Nodes[17]!.ys ∨ y ∈ s8_247Nodes[17]!.children.map Prod.fst := by
  change y < 247 at hy
  change 4 < r78_cross s8_247Tab s8_247Nodes[17]!.vs.toFinset y at hs
  rw [s8_247PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode17.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode17 hr s8_247PackedNode17Nodup
      (P:=4) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode17Guard ho hs

def s8_247PackedNode18 : ScalarNode := ⟨[1,2,3,8,125,186],[6],[],[]⟩
theorem s8_247PackedNode18Eq : s8_247Nodes[18]! = s8_247PackedNode18 := rfl
theorem s8_247PackedNode18Nodup : s8_247PackedNode18.vs.Nodup := by decide +kernel
theorem s8_247PackedNode18RangeB : (s8_247PackedNode18.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode18Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[18]! s8_247Cuts[18]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode18 9 = true
  decide +kernel
theorem s8_247PackedNode18Links : r78_scalarLinks s8_247Nodes 18 = true := by decide +kernel
theorem s8_247PackedNode18Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode18 9 0 247 = true := by decide +kernel
theorem s8_247PackedNode18Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[18]!.vs.toFinset)
    (hs : s8_247Cuts[18]! < r78_cross s8_247Tab s8_247Nodes[18]!.vs.toFinset y) :
    y ∈ s8_247Nodes[18]!.ys ∨ y ∈ s8_247Nodes[18]!.children.map Prod.fst := by
  change y < 247 at hy
  change 9 < r78_cross s8_247Tab s8_247Nodes[18]!.vs.toFinset y at hs
  rw [s8_247PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode18.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode18 hr s8_247PackedNode18Nodup
      (P:=9) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode18Guard ho hs

def s8_247PackedNode19 : ScalarNode := ⟨[1,2,3,8,186],[6,4,124],[],[(125,18)]⟩
theorem s8_247PackedNode19Eq : s8_247Nodes[19]! = s8_247PackedNode19 := rfl
theorem s8_247PackedNode19Nodup : s8_247PackedNode19.vs.Nodup := by decide +kernel
theorem s8_247PackedNode19RangeB : (s8_247PackedNode19.vs.all (fun a => decide (a < 247))) = true := by decide +kernel
theorem s8_247PackedNode19Bound : r78_exceptBoundOK s8_247Tab s8_247Nodes[19]! s8_247Cuts[19]! = true := by
  change r78_exceptBoundOK s8_247Tab s8_247PackedNode19 6 = true
  decide +kernel
theorem s8_247PackedNode19Links : r78_scalarLinks s8_247Nodes 19 = true := by decide +kernel
theorem s8_247PackedNode19Guard : r78_packExcept 247 s8_247Packed s8_247PackedNode19 6 0 247 = true := by decide +kernel
theorem s8_247PackedNode19Cov (y : Nat) (hy : y < s8_247Tab.d) (ho : y ∉ s8_247Nodes[19]!.vs.toFinset)
    (hs : s8_247Cuts[19]! < r78_cross s8_247Tab s8_247Nodes[19]!.vs.toFinset y) :
    y ∈ s8_247Nodes[19]!.ys ∨ y ∈ s8_247Nodes[19]!.children.map Prod.fst := by
  change y < 247 at hy
  change 6 < r78_cross s8_247Tab s8_247Nodes[19]!.vs.toFinset y at hs
  rw [s8_247PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_247PackedNode19.vs, a < s8_247Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_247PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_247Tab s8_247Packed s8_247PackedSpec s8_247PackedNode19 hr s8_247PackedNode19Nodup
      (P:=6) (lo:=0) (len:=247) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_247PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
