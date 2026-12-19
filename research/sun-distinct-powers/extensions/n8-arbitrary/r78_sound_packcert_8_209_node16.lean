import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode16 : ScalarNode := ⟨[1,7,43],[],[],[]⟩
theorem s8_209PackedNode16Eq : s8_209Nodes[16]! = s8_209PackedNode16 := rfl
theorem s8_209PackedNode16Nodup : s8_209PackedNode16.vs.Nodup := by decide +kernel
theorem s8_209PackedNode16RangeB : (s8_209PackedNode16.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode16Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[16]! s8_209Cuts[16]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode16 4 = true
  decide +kernel
theorem s8_209PackedNode16Links : r78_scalarLinks s8_209Nodes 16 = true := by decide +kernel
theorem s8_209PackedNode16Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode16 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode16Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[16]!.vs.toFinset)
    (hs : s8_209Cuts[16]! < r78_cross s8_209Tab s8_209Nodes[16]!.vs.toFinset y) :
    y ∈ s8_209Nodes[16]!.ys ∨ y ∈ s8_209Nodes[16]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[16]!.vs.toFinset y at hs
  rw [s8_209PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode16.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode16 hr s8_209PackedNode16Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode16Guard ho hs

def s8_209PackedNode17 : ScalarNode := ⟨[1,7,53],[3],[],[]⟩
theorem s8_209PackedNode17Eq : s8_209Nodes[17]! = s8_209PackedNode17 := rfl
theorem s8_209PackedNode17Nodup : s8_209PackedNode17.vs.Nodup := by decide +kernel
theorem s8_209PackedNode17RangeB : (s8_209PackedNode17.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode17Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[17]! s8_209Cuts[17]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode17 4 = true
  decide +kernel
theorem s8_209PackedNode17Links : r78_scalarLinks s8_209Nodes 17 = true := by decide +kernel
theorem s8_209PackedNode17Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode17 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode17Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[17]!.vs.toFinset)
    (hs : s8_209Cuts[17]! < r78_cross s8_209Tab s8_209Nodes[17]!.vs.toFinset y) :
    y ∈ s8_209Nodes[17]!.ys ∨ y ∈ s8_209Nodes[17]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[17]!.vs.toFinset y at hs
  rw [s8_209PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode17.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode17 hr s8_209PackedNode17Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode17Guard ho hs

def s8_209PackedNode18 : ScalarNode := ⟨[1,7,79],[72],[],[]⟩
theorem s8_209PackedNode18Eq : s8_209Nodes[18]! = s8_209PackedNode18 := rfl
theorem s8_209PackedNode18Nodup : s8_209PackedNode18.vs.Nodup := by decide +kernel
theorem s8_209PackedNode18RangeB : (s8_209PackedNode18.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode18Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[18]! s8_209Cuts[18]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode18 4 = true
  decide +kernel
theorem s8_209PackedNode18Links : r78_scalarLinks s8_209Nodes 18 = true := by decide +kernel
theorem s8_209PackedNode18Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode18 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode18Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[18]!.vs.toFinset)
    (hs : s8_209Cuts[18]! < r78_cross s8_209Tab s8_209Nodes[18]!.vs.toFinset y) :
    y ∈ s8_209Nodes[18]!.ys ∨ y ∈ s8_209Nodes[18]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[18]!.vs.toFinset y at hs
  rw [s8_209PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode18.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode18 hr s8_209PackedNode18Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode18Guard ho hs

def s8_209PackedNode19 : ScalarNode := ⟨[1,7,131],[53],[],[]⟩
theorem s8_209PackedNode19Eq : s8_209Nodes[19]! = s8_209PackedNode19 := rfl
theorem s8_209PackedNode19Nodup : s8_209PackedNode19.vs.Nodup := by decide +kernel
theorem s8_209PackedNode19RangeB : (s8_209PackedNode19.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode19Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[19]! s8_209Cuts[19]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode19 4 = true
  decide +kernel
theorem s8_209PackedNode19Links : r78_scalarLinks s8_209Nodes 19 = true := by decide +kernel
theorem s8_209PackedNode19Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode19 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode19Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[19]!.vs.toFinset)
    (hs : s8_209Cuts[19]! < r78_cross s8_209Tab s8_209Nodes[19]!.vs.toFinset y) :
    y ∈ s8_209Nodes[19]!.ys ∨ y ∈ s8_209Nodes[19]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[19]!.vs.toFinset y at hs
  rw [s8_209PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode19.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode19 hr s8_209PackedNode19Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
