import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode56 : ScalarNode := ⟨[1,7,41,75,82],[109,21],[],[]⟩
theorem s8_143PackedNode56Eq : s8_143Nodes[56]! = s8_143PackedNode56 := rfl
theorem s8_143PackedNode56Nodup : s8_143PackedNode56.vs.Nodup := by decide +kernel
theorem s8_143PackedNode56RangeB : (s8_143PackedNode56.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode56Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[56]! s8_143Cuts[56]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode56 7 = true
  decide +kernel
theorem s8_143PackedNode56Links : r78_scalarLinks s8_143Nodes 56 = true := by decide +kernel
theorem s8_143PackedNode56Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode56 7 0 143 = true := by decide +kernel
theorem s8_143PackedNode56Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[56]!.vs.toFinset)
    (hs : s8_143Cuts[56]! < r78_cross s8_143Tab s8_143Nodes[56]!.vs.toFinset y) :
    y ∈ s8_143Nodes[56]!.ys ∨ y ∈ s8_143Nodes[56]!.children.map Prod.fst := by
  change y < 143 at hy
  change 7 < r78_cross s8_143Tab s8_143Nodes[56]!.vs.toFinset y at hs
  rw [s8_143PackedNode56Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode56.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode56RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode56 hr s8_143PackedNode56Nodup
      (P:=7) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode56Guard ho hs

def s8_143PackedNode57 : ScalarNode := ⟨[1,7,41,82],[21,109],[],[(75,56)]⟩
theorem s8_143PackedNode57Eq : s8_143Nodes[57]! = s8_143PackedNode57 := rfl
theorem s8_143PackedNode57Nodup : s8_143PackedNode57.vs.Nodup := by decide +kernel
theorem s8_143PackedNode57RangeB : (s8_143PackedNode57.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode57Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[57]! s8_143Cuts[57]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode57 5 = true
  decide +kernel
theorem s8_143PackedNode57Links : r78_scalarLinks s8_143Nodes 57 = true := by decide +kernel
theorem s8_143PackedNode57Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode57 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode57Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[57]!.vs.toFinset)
    (hs : s8_143Cuts[57]! < r78_cross s8_143Tab s8_143Nodes[57]!.vs.toFinset y) :
    y ∈ s8_143Nodes[57]!.ys ∨ y ∈ s8_143Nodes[57]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[57]!.vs.toFinset y at hs
  rw [s8_143PackedNode57Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode57.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode57RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode57 hr s8_143PackedNode57Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode57Guard ho hs

def s8_143PackedNode58 : ScalarNode := ⟨[1,7,41],[75,21,48,3],[],[(109,55),(82,57)]⟩
theorem s8_143PackedNode58Eq : s8_143Nodes[58]! = s8_143PackedNode58 := rfl
theorem s8_143PackedNode58Nodup : s8_143PackedNode58.vs.Nodup := by decide +kernel
theorem s8_143PackedNode58RangeB : (s8_143PackedNode58.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode58Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[58]! s8_143Cuts[58]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode58 3 = true
  decide +kernel
theorem s8_143PackedNode58Links : r78_scalarLinks s8_143Nodes 58 = true := by decide +kernel
theorem s8_143PackedNode58Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode58 3 0 143 = true := by decide +kernel
theorem s8_143PackedNode58Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[58]!.vs.toFinset)
    (hs : s8_143Cuts[58]! < r78_cross s8_143Tab s8_143Nodes[58]!.vs.toFinset y) :
    y ∈ s8_143Nodes[58]!.ys ∨ y ∈ s8_143Nodes[58]!.children.map Prod.fst := by
  change y < 143 at hy
  change 3 < r78_cross s8_143Tab s8_143Nodes[58]!.vs.toFinset y at hs
  rw [s8_143PackedNode58Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode58.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode58RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode58 hr s8_143PackedNode58Nodup
      (P:=3) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode58Guard ho hs

def s8_143PackedNode59 : ScalarNode := ⟨[1,7,58],[],[],[]⟩
theorem s8_143PackedNode59Eq : s8_143Nodes[59]! = s8_143PackedNode59 := rfl
theorem s8_143PackedNode59Nodup : s8_143PackedNode59.vs.Nodup := by decide +kernel
theorem s8_143PackedNode59RangeB : (s8_143PackedNode59.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode59Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[59]! s8_143Cuts[59]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode59 4 = true
  decide +kernel
theorem s8_143PackedNode59Links : r78_scalarLinks s8_143Nodes 59 = true := by decide +kernel
theorem s8_143PackedNode59Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode59 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode59Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[59]!.vs.toFinset)
    (hs : s8_143Cuts[59]! < r78_cross s8_143Tab s8_143Nodes[59]!.vs.toFinset y) :
    y ∈ s8_143Nodes[59]!.ys ∨ y ∈ s8_143Nodes[59]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[59]!.vs.toFinset y at hs
  rw [s8_143PackedNode59Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode59.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode59RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode59 hr s8_143PackedNode59Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode59Guard ho hs

end SunDistinctPowers.EightLocal.R78
