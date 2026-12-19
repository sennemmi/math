import r78_sound_packcert_8_221_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_221PackedNode48 : ScalarNode := ⟨[1,32,113],[],[],[]⟩
theorem s8_221PackedNode48Eq : s8_221Nodes[48]! = s8_221PackedNode48 := rfl
theorem s8_221PackedNode48Nodup : s8_221PackedNode48.vs.Nodup := by decide +kernel
theorem s8_221PackedNode48RangeB : (s8_221PackedNode48.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode48Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[48]! s8_221Cuts[48]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode48 4 = true
  decide +kernel
theorem s8_221PackedNode48Links : r78_scalarLinks s8_221Nodes 48 = true := by decide +kernel
theorem s8_221PackedNode48Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode48 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode48Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[48]!.vs.toFinset)
    (hs : s8_221Cuts[48]! < r78_cross s8_221Tab s8_221Nodes[48]!.vs.toFinset y) :
    y ∈ s8_221Nodes[48]!.ys ∨ y ∈ s8_221Nodes[48]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[48]!.vs.toFinset y at hs
  rw [s8_221PackedNode48Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode48.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode48RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode48 hr s8_221PackedNode48Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode48Guard ho hs

def s8_221PackedNode49 : ScalarNode := ⟨[1,32,114],[],[],[]⟩
theorem s8_221PackedNode49Eq : s8_221Nodes[49]! = s8_221PackedNode49 := rfl
theorem s8_221PackedNode49Nodup : s8_221PackedNode49.vs.Nodup := by decide +kernel
theorem s8_221PackedNode49RangeB : (s8_221PackedNode49.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode49Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[49]! s8_221Cuts[49]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode49 4 = true
  decide +kernel
theorem s8_221PackedNode49Links : r78_scalarLinks s8_221Nodes 49 = true := by decide +kernel
theorem s8_221PackedNode49Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode49 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode49Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[49]!.vs.toFinset)
    (hs : s8_221Cuts[49]! < r78_cross s8_221Tab s8_221Nodes[49]!.vs.toFinset y) :
    y ∈ s8_221Nodes[49]!.ys ∨ y ∈ s8_221Nodes[49]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[49]!.vs.toFinset y at hs
  rw [s8_221PackedNode49Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode49.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode49RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode49 hr s8_221PackedNode49Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode49Guard ho hs

def s8_221PackedNode50 : ScalarNode := ⟨[1,32,167],[],[],[]⟩
theorem s8_221PackedNode50Eq : s8_221Nodes[50]! = s8_221PackedNode50 := rfl
theorem s8_221PackedNode50Nodup : s8_221PackedNode50.vs.Nodup := by decide +kernel
theorem s8_221PackedNode50RangeB : (s8_221PackedNode50.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode50Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[50]! s8_221Cuts[50]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode50 4 = true
  decide +kernel
theorem s8_221PackedNode50Links : r78_scalarLinks s8_221Nodes 50 = true := by decide +kernel
theorem s8_221PackedNode50Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode50 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode50Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[50]!.vs.toFinset)
    (hs : s8_221Cuts[50]! < r78_cross s8_221Tab s8_221Nodes[50]!.vs.toFinset y) :
    y ∈ s8_221Nodes[50]!.ys ∨ y ∈ s8_221Nodes[50]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[50]!.vs.toFinset y at hs
  rw [s8_221PackedNode50Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode50.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode50RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode50 hr s8_221PackedNode50Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode50Guard ho hs

def s8_221PackedNode51 : ScalarNode := ⟨[1,38,95],[],[],[]⟩
theorem s8_221PackedNode51Eq : s8_221Nodes[51]! = s8_221PackedNode51 := rfl
theorem s8_221PackedNode51Nodup : s8_221PackedNode51.vs.Nodup := by decide +kernel
theorem s8_221PackedNode51RangeB : (s8_221PackedNode51.vs.all (fun a => decide (a < 221))) = true := by decide +kernel
theorem s8_221PackedNode51Bound : r78_exceptBoundOK s8_221Tab s8_221Nodes[51]! s8_221Cuts[51]! = true := by
  change r78_exceptBoundOK s8_221Tab s8_221PackedNode51 4 = true
  decide +kernel
theorem s8_221PackedNode51Links : r78_scalarLinks s8_221Nodes 51 = true := by decide +kernel
theorem s8_221PackedNode51Guard : r78_packExcept 221 s8_221Packed s8_221PackedNode51 4 0 221 = true := by decide +kernel
theorem s8_221PackedNode51Cov (y : Nat) (hy : y < s8_221Tab.d) (ho : y ∉ s8_221Nodes[51]!.vs.toFinset)
    (hs : s8_221Cuts[51]! < r78_cross s8_221Tab s8_221Nodes[51]!.vs.toFinset y) :
    y ∈ s8_221Nodes[51]!.ys ∨ y ∈ s8_221Nodes[51]!.children.map Prod.fst := by
  change y < 221 at hy
  change 4 < r78_cross s8_221Tab s8_221Nodes[51]!.vs.toFinset y at hs
  rw [s8_221PackedNode51Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_221PackedNode51.vs, a < s8_221Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_221PackedNode51RangeB a ha)
  apply r78_packExcept_spec s8_221Tab s8_221Packed s8_221PackedSpec s8_221PackedNode51 hr s8_221PackedNode51Nodup
      (P:=4) (lo:=0) (len:=221) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_221PackedNode51Guard ho hs

end SunDistinctPowers.EightLocal.R78
