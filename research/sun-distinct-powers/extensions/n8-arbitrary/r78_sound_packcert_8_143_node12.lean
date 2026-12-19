import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode12 : ScalarNode := ⟨[1,3,41,108],[73,72],[],[]⟩
theorem s8_143PackedNode12Eq : s8_143Nodes[12]! = s8_143PackedNode12 := rfl
theorem s8_143PackedNode12Nodup : s8_143PackedNode12.vs.Nodup := by decide +kernel
theorem s8_143PackedNode12RangeB : (s8_143PackedNode12.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode12Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[12]! s8_143Cuts[12]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode12 5 = true
  decide +kernel
theorem s8_143PackedNode12Links : r78_scalarLinks s8_143Nodes 12 = true := by decide +kernel
theorem s8_143PackedNode12Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode12 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode12Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[12]!.vs.toFinset)
    (hs : s8_143Cuts[12]! < r78_cross s8_143Tab s8_143Nodes[12]!.vs.toFinset y) :
    y ∈ s8_143Nodes[12]!.ys ∨ y ∈ s8_143Nodes[12]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[12]!.vs.toFinset y at hs
  rw [s8_143PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode12.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode12 hr s8_143PackedNode12Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode12Guard ho hs

def s8_143PackedNode13 : ScalarNode := ⟨[1,3,41],[73],[],[(108,12)]⟩
theorem s8_143PackedNode13Eq : s8_143Nodes[13]! = s8_143PackedNode13 := rfl
theorem s8_143PackedNode13Nodup : s8_143PackedNode13.vs.Nodup := by decide +kernel
theorem s8_143PackedNode13RangeB : (s8_143PackedNode13.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode13Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[13]! s8_143Cuts[13]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode13 4 = true
  decide +kernel
theorem s8_143PackedNode13Links : r78_scalarLinks s8_143Nodes 13 = true := by decide +kernel
theorem s8_143PackedNode13Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode13 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode13Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[13]!.vs.toFinset)
    (hs : s8_143Cuts[13]! < r78_cross s8_143Tab s8_143Nodes[13]!.vs.toFinset y) :
    y ∈ s8_143Nodes[13]!.ys ∨ y ∈ s8_143Nodes[13]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[13]!.vs.toFinset y at hs
  rw [s8_143PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode13.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode13 hr s8_143PackedNode13Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode13Guard ho hs

def s8_143PackedNode14 : ScalarNode := ⟨[1,3,62],[4],[],[]⟩
theorem s8_143PackedNode14Eq : s8_143Nodes[14]! = s8_143PackedNode14 := rfl
theorem s8_143PackedNode14Nodup : s8_143PackedNode14.vs.Nodup := by decide +kernel
theorem s8_143PackedNode14RangeB : (s8_143PackedNode14.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode14Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[14]! s8_143Cuts[14]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode14 4 = true
  decide +kernel
theorem s8_143PackedNode14Links : r78_scalarLinks s8_143Nodes 14 = true := by decide +kernel
theorem s8_143PackedNode14Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode14 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode14Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[14]!.vs.toFinset)
    (hs : s8_143Cuts[14]! < r78_cross s8_143Tab s8_143Nodes[14]!.vs.toFinset y) :
    y ∈ s8_143Nodes[14]!.ys ∨ y ∈ s8_143Nodes[14]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[14]!.vs.toFinset y at hs
  rw [s8_143PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode14.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode14 hr s8_143PackedNode14Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode14Guard ho hs

def s8_143PackedNode15 : ScalarNode := ⟨[1,2,3,73,82],[72,6],[],[]⟩
theorem s8_143PackedNode15Eq : s8_143Nodes[15]! = s8_143PackedNode15 := rfl
theorem s8_143PackedNode15Nodup : s8_143PackedNode15.vs.Nodup := by decide +kernel
theorem s8_143PackedNode15RangeB : (s8_143PackedNode15.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode15Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[15]! s8_143Cuts[15]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode15 7 = true
  decide +kernel
theorem s8_143PackedNode15Links : r78_scalarLinks s8_143Nodes 15 = true := by decide +kernel
theorem s8_143PackedNode15Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode15 7 0 143 = true := by decide +kernel
theorem s8_143PackedNode15Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[15]!.vs.toFinset)
    (hs : s8_143Cuts[15]! < r78_cross s8_143Tab s8_143Nodes[15]!.vs.toFinset y) :
    y ∈ s8_143Nodes[15]!.ys ∨ y ∈ s8_143Nodes[15]!.children.map Prod.fst := by
  change y < 143 at hy
  change 7 < r78_cross s8_143Tab s8_143Nodes[15]!.vs.toFinset y at hs
  rw [s8_143PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode15.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode15 hr s8_143PackedNode15Nodup
      (P:=7) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
