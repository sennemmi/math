import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode12 : ScalarNode := ⟨[1,4,150,158],[8,79,2],[],[(75,11)]⟩
theorem s8_221PackedNode12Eq : s8_221Nodes[12]! = s8_221PackedNode12 := rfl
theorem s8_221PackedNode12Nodup : s8_221PackedNode12.vs.Nodup := by decide +kernel
theorem s8_221PackedNode12RangeB : (s8_221PackedNode12.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode12Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[12]! s8_221Cuts[12]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode12 5 = true
  decide +kernel
theorem s8_221PackedNode12Links : r78_scalarLinks s8_221Nodes 12 = true := by decide +kernel
theorem s8_221PackedNode12Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode12 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode12Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[12]!.vs.toFinset)
    (hs : s8_221Cuts[12]! < r78_cross s8_221Tab s8_221Nodes[12]!.vs.toFinset y) :
    y ∈ s8_221Nodes[12]!.ys ∨ y ∈ s8_221Nodes[12]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[12]!.vs.toFinset y at hs
  rw [s8_221PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode12.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode12 hr s8_221PackedNode12Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode12Guard ho hs

def s8_221PackedNode13 : ScalarNode := ⟨[1,4,75,158],[79,8,2],[],[(150,11)]⟩
theorem s8_221PackedNode13Eq : s8_221Nodes[13]! = s8_221PackedNode13 := rfl
theorem s8_221PackedNode13Nodup : s8_221PackedNode13.vs.Nodup := by decide +kernel
theorem s8_221PackedNode13RangeB : (s8_221PackedNode13.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode13Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[13]! s8_221Cuts[13]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode13 5 = true
  decide +kernel
theorem s8_221PackedNode13Links : r78_scalarLinks s8_221Nodes 13 = true := by decide +kernel
theorem s8_221PackedNode13Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode13 5 0 221 = true := by decide +kernel
theorem s8_221PackedNode13Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[13]!.vs.toFinset)
    (hs : s8_221Cuts[13]! < r78_cross s8_221Tab s8_221Nodes[13]!.vs.toFinset y) :
    y ∈ s8_221Nodes[13]!.ys ∨ y ∈ s8_221Nodes[13]!.children.map Prod.fst := by
  change y < 221 at hy
  change 5 < r78_cross s8_221Tab s8_221Nodes[13]!.vs.toFinset y at hs
  rw [s8_221PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode13.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode13 hr s8_221PackedNode13Nodup
      (P:=5) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode13Guard ho hs

def s8_221PackedNode14 : ScalarNode := ⟨[1,4,158],[8],[],[(150,12),(75,13)]⟩
theorem s8_221PackedNode14Eq : s8_221Nodes[14]! = s8_221PackedNode14 := rfl
theorem s8_221PackedNode14Nodup : s8_221PackedNode14.vs.Nodup := by decide +kernel
theorem s8_221PackedNode14RangeB : (s8_221PackedNode14.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode14Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[14]! s8_221Cuts[14]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode14 4 = true
  decide +kernel
theorem s8_221PackedNode14Links : r78_scalarLinks s8_221Nodes 14 = true := by decide +kernel
theorem s8_221PackedNode14Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode14 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode14Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[14]!.vs.toFinset)
    (hs : s8_221Cuts[14]! < r78_cross s8_221Tab s8_221Nodes[14]!.vs.toFinset y) :
    y ∈ s8_221Nodes[14]!.ys ∨ y ∈ s8_221Nodes[14]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[14]!.vs.toFinset y at hs
  rw [s8_221PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode14.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode14 hr s8_221PackedNode14Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode14Guard ho hs

def s8_221PackedNode15 : ScalarNode := ⟨[1,4,194],[],[],[]⟩
theorem s8_221PackedNode15Eq : s8_221Nodes[15]! = s8_221PackedNode15 := rfl
theorem s8_221PackedNode15Nodup : s8_221PackedNode15.vs.Nodup := by decide +kernel
theorem s8_221PackedNode15RangeB : (s8_221PackedNode15.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode15Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[15]! s8_221Cuts[15]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode15 4 = true
  decide +kernel
theorem s8_221PackedNode15Links : r78_scalarLinks s8_221Nodes 15 = true := by decide +kernel
theorem s8_221PackedNode15Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode15 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode15Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[15]!.vs.toFinset)
    (hs : s8_221Cuts[15]! < r78_cross s8_221Tab s8_221Nodes[15]!.vs.toFinset y) :
    y ∈ s8_221Nodes[15]!.ys ∨ y ∈ s8_221Nodes[15]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[15]!.vs.toFinset y at hs
  rw [s8_221PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode15.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode15 hr s8_221PackedNode15Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
