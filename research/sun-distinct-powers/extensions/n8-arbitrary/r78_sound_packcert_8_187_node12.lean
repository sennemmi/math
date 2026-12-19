import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode12 : ScalarNode := ⟨[1,4,6,8,24],[3,2,16],[],[(12,11)]⟩
theorem s8_187PackedNode12Eq : s8_187Nodes[12]! = s8_187PackedNode12 := rfl
theorem s8_187PackedNode12Nodup : s8_187PackedNode12.vs.Nodup := by decide +kernel
theorem s8_187PackedNode12RangeB : (s8_187PackedNode12.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode12Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[12]! s8_187Cuts[12]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode12 6 = true
  decide +kernel
theorem s8_187PackedNode12Links : r78_scalarLinks s8_187Nodes 12 = true := by decide +kernel
theorem s8_187PackedNode12Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode12 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode12Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[12]!.vs.toFinset)
    (hs : s8_187Cuts[12]! < r78_cross s8_187Tab s8_187Nodes[12]!.vs.toFinset y) :
    y ∈ s8_187Nodes[12]!.ys ∨ y ∈ s8_187Nodes[12]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[12]!.vs.toFinset y at hs
  rw [s8_187PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode12.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode12RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode12 hr s8_187PackedNode12Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode12Guard ho hs

def s8_187PackedNode13 : ScalarNode := ⟨[1,4,8,24],[],[],[(6,12)]⟩
theorem s8_187PackedNode13Eq : s8_187Nodes[13]! = s8_187PackedNode13 := rfl
theorem s8_187PackedNode13Nodup : s8_187PackedNode13.vs.Nodup := by decide +kernel
theorem s8_187PackedNode13RangeB : (s8_187PackedNode13.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode13Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[13]! s8_187Cuts[13]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode13 6 = true
  decide +kernel
theorem s8_187PackedNode13Links : r78_scalarLinks s8_187Nodes 13 = true := by decide +kernel
theorem s8_187PackedNode13Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode13 6 0 187 = true := by decide +kernel
theorem s8_187PackedNode13Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[13]!.vs.toFinset)
    (hs : s8_187Cuts[13]! < r78_cross s8_187Tab s8_187Nodes[13]!.vs.toFinset y) :
    y ∈ s8_187Nodes[13]!.ys ∨ y ∈ s8_187Nodes[13]!.children.map Prod.fst := by
  change y < 187 at hy
  change 6 < r78_cross s8_187Tab s8_187Nodes[13]!.vs.toFinset y at hs
  rw [s8_187PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode13.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode13RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode13 hr s8_187PackedNode13Nodup
      (P:=6) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode13Guard ho hs

def s8_187PackedNode14 : ScalarNode := ⟨[1,4,6,24],[3,12,2],[],[(8,12)]⟩
theorem s8_187PackedNode14Eq : s8_187Nodes[14]! = s8_187PackedNode14 := rfl
theorem s8_187PackedNode14Nodup : s8_187PackedNode14.vs.Nodup := by decide +kernel
theorem s8_187PackedNode14RangeB : (s8_187PackedNode14.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode14Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[14]! s8_187Cuts[14]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode14 5 = true
  decide +kernel
theorem s8_187PackedNode14Links : r78_scalarLinks s8_187Nodes 14 = true := by decide +kernel
theorem s8_187PackedNode14Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode14 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode14Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[14]!.vs.toFinset)
    (hs : s8_187Cuts[14]! < r78_cross s8_187Tab s8_187Nodes[14]!.vs.toFinset y) :
    y ∈ s8_187Nodes[14]!.ys ∨ y ∈ s8_187Nodes[14]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[14]!.vs.toFinset y at hs
  rw [s8_187PackedNode14Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode14.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode14RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode14 hr s8_187PackedNode14Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode14Guard ho hs

def s8_187PackedNode15 : ScalarNode := ⟨[1,4,24],[3],[],[(8,13),(6,14)]⟩
theorem s8_187PackedNode15Eq : s8_187Nodes[15]! = s8_187PackedNode15 := rfl
theorem s8_187PackedNode15Nodup : s8_187PackedNode15.vs.Nodup := by decide +kernel
theorem s8_187PackedNode15RangeB : (s8_187PackedNode15.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode15Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[15]! s8_187Cuts[15]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode15 4 = true
  decide +kernel
theorem s8_187PackedNode15Links : r78_scalarLinks s8_187Nodes 15 = true := by decide +kernel
theorem s8_187PackedNode15Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode15 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode15Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[15]!.vs.toFinset)
    (hs : s8_187Cuts[15]! < r78_cross s8_187Tab s8_187Nodes[15]!.vs.toFinset y) :
    y ∈ s8_187Nodes[15]!.ys ∨ y ∈ s8_187Nodes[15]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[15]!.vs.toFinset y at hs
  rw [s8_187PackedNode15Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode15.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode15RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode15 hr s8_187PackedNode15Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode15Guard ho hs

end SunDistinctPowers.EightLocal.R78
