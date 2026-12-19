import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode12 : ScalarNode := ⟨[1,6,43],[],[],[]⟩
theorem s8_253PackedNode12Eq : s8_253Nodes[12]! = s8_253PackedNode12 := rfl
theorem s8_253PackedNode12Nodup : s8_253PackedNode12.vs.Nodup := by decide +kernel
theorem s8_253PackedNode12RangeB : (s8_253PackedNode12.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode12Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[12]! s8_253Cuts[12]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode12 4 = true
  decide +kernel
theorem s8_253PackedNode12Links : r78_scalarLinks s8_253Nodes 12 = true := by decide +kernel
theorem s8_253PackedNode12Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode12 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode12Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[12]!.vs.toFinset)
    (hs : s8_253Cuts[12]! < r78_cross s8_253Tab s8_253Nodes[12]!.vs.toFinset y) :
    y ∈ s8_253Nodes[12]!.ys ∨ y ∈ s8_253Nodes[12]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[12]!.vs.toFinset y at hs
  rw [s8_253PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode12.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode12 hr s8_253PackedNode12Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode12Guard ho hs

def s8_253PackedNode13 : ScalarNode := ⟨[1,6,159],[],[],[]⟩
theorem s8_253PackedNode13Eq : s8_253Nodes[13]! = s8_253PackedNode13 := rfl
theorem s8_253PackedNode13Nodup : s8_253PackedNode13.vs.Nodup := by decide +kernel
theorem s8_253PackedNode13RangeB : (s8_253PackedNode13.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode13Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[13]! s8_253Cuts[13]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode13 4 = true
  decide +kernel
theorem s8_253PackedNode13Links : r78_scalarLinks s8_253Nodes 13 = true := by decide +kernel
theorem s8_253PackedNode13Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode13 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode13Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[13]!.vs.toFinset)
    (hs : s8_253Cuts[13]! < r78_cross s8_253Tab s8_253Nodes[13]!.vs.toFinset y) :
    y ∈ s8_253Nodes[13]!.ys ∨ y ∈ s8_253Nodes[13]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[13]!.vs.toFinset y at hs
  rw [s8_253PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode13.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode13 hr s8_253PackedNode13Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode13Guard ho hs

def s8_253PackedNode14 : ScalarNode := ⟨[1,6,212],[],[],[]⟩
theorem s8_253PackedNode14Eq : s8_253Nodes[14]! = s8_253PackedNode14 := rfl
theorem s8_253PackedNode14Nodup : s8_253PackedNode14.vs.Nodup := by decide +kernel
theorem s8_253PackedNode14RangeB : (s8_253PackedNode14.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode14Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[14]! s8_253Cuts[14]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode14 4 = true
  decide +kernel
theorem s8_253PackedNode14Links : r78_scalarLinks s8_253Nodes 14 = true := by decide +kernel
theorem s8_253PackedNode14Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode14 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode14Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[14]!.vs.toFinset)
    (hs : s8_253Cuts[14]! < r78_cross s8_253Tab s8_253Nodes[14]!.vs.toFinset y) :
    y ∈ s8_253Nodes[14]!.ys ∨ y ∈ s8_253Nodes[14]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[14]!.vs.toFinset y at hs
  rw [s8_253PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode14.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode14 hr s8_253PackedNode14Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode14Guard ho hs

def s8_253PackedNode15 : ScalarNode := ⟨[1,6,222],[],[],[]⟩
theorem s8_253PackedNode15Eq : s8_253Nodes[15]! = s8_253PackedNode15 := rfl
theorem s8_253PackedNode15Nodup : s8_253PackedNode15.vs.Nodup := by decide +kernel
theorem s8_253PackedNode15RangeB : (s8_253PackedNode15.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode15Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[15]! s8_253Cuts[15]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode15 4 = true
  decide +kernel
theorem s8_253PackedNode15Links : r78_scalarLinks s8_253Nodes 15 = true := by decide +kernel
theorem s8_253PackedNode15Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode15 4 0 253 = true := by decide +kernel
theorem s8_253PackedNode15Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[15]!.vs.toFinset)
    (hs : s8_253Cuts[15]! < r78_cross s8_253Tab s8_253Nodes[15]!.vs.toFinset y) :
    y ∈ s8_253Nodes[15]!.ys ∨ y ∈ s8_253Nodes[15]!.children.map Prod.fst := by
  change y < 253 at hy
  change 4 < r78_cross s8_253Tab s8_253Nodes[15]!.vs.toFinset y at hs
  rw [s8_253PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode15.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode15 hr s8_253PackedNode15Nodup
      (P:=4) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
