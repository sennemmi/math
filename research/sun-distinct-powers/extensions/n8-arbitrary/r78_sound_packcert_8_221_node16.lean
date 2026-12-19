import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode16 : ScalarNode := ⟨[1,5,32],[],[],[]⟩
theorem s8_221PackedNode16Eq : s8_221Nodes[16]! = s8_221PackedNode16 := rfl
theorem s8_221PackedNode16Nodup : s8_221PackedNode16.vs.Nodup := by decide +kernel
theorem s8_221PackedNode16RangeB : (s8_221PackedNode16.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode16Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[16]! s8_221Cuts[16]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode16 4 = true
  decide +kernel
theorem s8_221PackedNode16Links : r78_scalarLinks s8_221Nodes 16 = true := by decide +kernel
theorem s8_221PackedNode16Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode16 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode16Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[16]!.vs.toFinset)
    (hs : s8_221Cuts[16]! < r78_cross s8_221Tab s8_221Nodes[16]!.vs.toFinset y) :
    y ∈ s8_221Nodes[16]!.ys ∨ y ∈ s8_221Nodes[16]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[16]!.vs.toFinset y at hs
  rw [s8_221PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode16.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode16 hr s8_221PackedNode16Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode16Guard ho hs

def s8_221PackedNode17 : ScalarNode := ⟨[1,5,64],[],[],[]⟩
theorem s8_221PackedNode17Eq : s8_221Nodes[17]! = s8_221PackedNode17 := rfl
theorem s8_221PackedNode17Nodup : s8_221PackedNode17.vs.Nodup := by decide +kernel
theorem s8_221PackedNode17RangeB : (s8_221PackedNode17.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode17Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[17]! s8_221Cuts[17]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode17 4 = true
  decide +kernel
theorem s8_221PackedNode17Links : r78_scalarLinks s8_221Nodes 17 = true := by decide +kernel
theorem s8_221PackedNode17Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode17 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode17Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[17]!.vs.toFinset)
    (hs : s8_221Cuts[17]! < r78_cross s8_221Tab s8_221Nodes[17]!.vs.toFinset y) :
    y ∈ s8_221Nodes[17]!.ys ∨ y ∈ s8_221Nodes[17]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[17]!.vs.toFinset y at hs
  rw [s8_221PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode17.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode17 hr s8_221PackedNode17Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode17Guard ho hs

def s8_221PackedNode18 : ScalarNode := ⟨[1,5,159],[],[],[]⟩
theorem s8_221PackedNode18Eq : s8_221Nodes[18]! = s8_221PackedNode18 := rfl
theorem s8_221PackedNode18Nodup : s8_221PackedNode18.vs.Nodup := by decide +kernel
theorem s8_221PackedNode18RangeB : (s8_221PackedNode18.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode18Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[18]! s8_221Cuts[18]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode18 4 = true
  decide +kernel
theorem s8_221PackedNode18Links : r78_scalarLinks s8_221Nodes 18 = true := by decide +kernel
theorem s8_221PackedNode18Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode18 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode18Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[18]!.vs.toFinset)
    (hs : s8_221Cuts[18]! < r78_cross s8_221Tab s8_221Nodes[18]!.vs.toFinset y) :
    y ∈ s8_221Nodes[18]!.ys ∨ y ∈ s8_221Nodes[18]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[18]!.vs.toFinset y at hs
  rw [s8_221PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode18.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode18 hr s8_221PackedNode18Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode18Guard ho hs

def s8_221PackedNode19 : ScalarNode := ⟨[1,5,190],[],[],[]⟩
theorem s8_221PackedNode19Eq : s8_221Nodes[19]! = s8_221PackedNode19 := rfl
theorem s8_221PackedNode19Nodup : s8_221PackedNode19.vs.Nodup := by decide +kernel
theorem s8_221PackedNode19RangeB : (s8_221PackedNode19.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode19Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[19]! s8_221Cuts[19]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode19 4 = true
  decide +kernel
theorem s8_221PackedNode19Links : r78_scalarLinks s8_221Nodes 19 = true := by decide +kernel
theorem s8_221PackedNode19Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode19 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode19Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[19]!.vs.toFinset)
    (hs : s8_221Cuts[19]! < r78_cross s8_221Tab s8_221Nodes[19]!.vs.toFinset y) :
    y ∈ s8_221Nodes[19]!.ys ∨ y ∈ s8_221Nodes[19]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[19]!.vs.toFinset y at hs
  rw [s8_221PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode19.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode19 hr s8_221PackedNode19Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
