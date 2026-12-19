import r78_sound_packcert_8_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_209PackedNode12 : ScalarNode := ⟨[1,5,30],[112,20,15,10],[],[]⟩
theorem s8_209PackedNode12Eq : s8_209Nodes[12]! = s8_209PackedNode12 := rfl
theorem s8_209PackedNode12Nodup : s8_209PackedNode12.vs.Nodup := by decide +kernel
theorem s8_209PackedNode12RangeB : (s8_209PackedNode12.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode12Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[12]! s8_209Cuts[12]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode12 3 = true
  decide +kernel
theorem s8_209PackedNode12Links : r78_scalarLinks s8_209Nodes 12 = true := by decide +kernel
theorem s8_209PackedNode12Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode12 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode12Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[12]!.vs.toFinset)
    (hs : s8_209Cuts[12]! < r78_cross s8_209Tab s8_209Nodes[12]!.vs.toFinset y) :
    y ∈ s8_209Nodes[12]!.ys ∨ y ∈ s8_209Nodes[12]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[12]!.vs.toFinset y at hs
  rw [s8_209PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode12.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode12 hr s8_209PackedNode12Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode12Guard ho hs

def s8_209PackedNode13 : ScalarNode := ⟨[1,5,35],[157,140,105,70],[],[]⟩
theorem s8_209PackedNode13Eq : s8_209Nodes[13]! = s8_209PackedNode13 := rfl
theorem s8_209PackedNode13Nodup : s8_209PackedNode13.vs.Nodup := by decide +kernel
theorem s8_209PackedNode13RangeB : (s8_209PackedNode13.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode13Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[13]! s8_209Cuts[13]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode13 3 = true
  decide +kernel
theorem s8_209PackedNode13Links : r78_scalarLinks s8_209Nodes 13 = true := by decide +kernel
theorem s8_209PackedNode13Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode13 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode13Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[13]!.vs.toFinset)
    (hs : s8_209Cuts[13]! < r78_cross s8_209Tab s8_209Nodes[13]!.vs.toFinset y) :
    y ∈ s8_209Nodes[13]!.ys ∨ y ∈ s8_209Nodes[13]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[13]!.vs.toFinset y at hs
  rw [s8_209PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode13.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode13 hr s8_209PackedNode13Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode13Guard ho hs

def s8_209PackedNode14 : ScalarNode := ⟨[1,5,180],[141,107,3,2],[],[]⟩
theorem s8_209PackedNode14Eq : s8_209Nodes[14]! = s8_209PackedNode14 := rfl
theorem s8_209PackedNode14Nodup : s8_209PackedNode14.vs.Nodup := by decide +kernel
theorem s8_209PackedNode14RangeB : (s8_209PackedNode14.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode14Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[14]! s8_209Cuts[14]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode14 3 = true
  decide +kernel
theorem s8_209PackedNode14Links : r78_scalarLinks s8_209Nodes 14 = true := by decide +kernel
theorem s8_209PackedNode14Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode14 3 0 209 = true := by decide +kernel
theorem s8_209PackedNode14Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[14]!.vs.toFinset)
    (hs : s8_209Cuts[14]! < r78_cross s8_209Tab s8_209Nodes[14]!.vs.toFinset y) :
    y ∈ s8_209Nodes[14]!.ys ∨ y ∈ s8_209Nodes[14]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s8_209Tab s8_209Nodes[14]!.vs.toFinset y at hs
  rw [s8_209PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode14.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode14 hr s8_209PackedNode14Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode14Guard ho hs

def s8_209PackedNode15 : ScalarNode := ⟨[1,6,35],[],[],[]⟩
theorem s8_209PackedNode15Eq : s8_209Nodes[15]! = s8_209PackedNode15 := rfl
theorem s8_209PackedNode15Nodup : s8_209PackedNode15.vs.Nodup := by decide +kernel
theorem s8_209PackedNode15RangeB : (s8_209PackedNode15.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s8_209PackedNode15Bound : r78_exceptBoundOK s8_209Tab s8_209Nodes[15]! s8_209Cuts[15]! = true := by
  change r78_exceptBoundOK s8_209Tab s8_209PackedNode15 4 = true
  decide +kernel
theorem s8_209PackedNode15Links : r78_scalarLinks s8_209Nodes 15 = true := by decide +kernel
theorem s8_209PackedNode15Guard : r78_packExcept 209 s8_209Packed s8_209PackedNode15 4 0 209 = true := by decide +kernel
theorem s8_209PackedNode15Cov (y : Nat) (hy : y < s8_209Tab.d) (ho : y ∉ s8_209Nodes[15]!.vs.toFinset)
    (hs : s8_209Cuts[15]! < r78_cross s8_209Tab s8_209Nodes[15]!.vs.toFinset y) :
    y ∈ s8_209Nodes[15]!.ys ∨ y ∈ s8_209Nodes[15]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s8_209Tab s8_209Nodes[15]!.vs.toFinset y at hs
  rw [s8_209PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_209PackedNode15.vs, a < s8_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_209PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_209Tab s8_209Packed s8_209PackedSpec s8_209PackedNode15 hr s8_209PackedNode15Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_209PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
