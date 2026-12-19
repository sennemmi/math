import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode64 : ScalarNode := ⟨[1,7,49,96],[2,4],[],[(48,63)]⟩
theorem s8_143PackedNode64Eq : s8_143Nodes[64]! = s8_143PackedNode64 := rfl
theorem s8_143PackedNode64Nodup : s8_143PackedNode64.vs.Nodup := by decide +kernel
theorem s8_143PackedNode64RangeB : (s8_143PackedNode64.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode64Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[64]! s8_143Cuts[64]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode64 5 = true
  decide +kernel
theorem s8_143PackedNode64Links : r78_scalarLinks s8_143Nodes 64 = true := by decide +kernel
theorem s8_143PackedNode64Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode64 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode64Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[64]!.vs.toFinset)
    (hs : s8_143Cuts[64]! < r78_cross s8_143Tab s8_143Nodes[64]!.vs.toFinset y) :
    y ∈ s8_143Nodes[64]!.ys ∨ y ∈ s8_143Nodes[64]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[64]!.vs.toFinset y at hs
  rw [s8_143PackedNode64Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode64.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode64RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode64 hr s8_143PackedNode64Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode64Guard ho hs

def s8_143PackedNode65 : ScalarNode := ⟨[1,7,48,96],[72,24,2],[],[(49,63)]⟩
theorem s8_143PackedNode65Eq : s8_143Nodes[65]! = s8_143PackedNode65 := rfl
theorem s8_143PackedNode65Nodup : s8_143PackedNode65.vs.Nodup := by decide +kernel
theorem s8_143PackedNode65RangeB : (s8_143PackedNode65.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode65Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[65]! s8_143Cuts[65]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode65 5 = true
  decide +kernel
theorem s8_143PackedNode65Links : r78_scalarLinks s8_143Nodes 65 = true := by decide +kernel
theorem s8_143PackedNode65Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode65 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode65Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[65]!.vs.toFinset)
    (hs : s8_143Cuts[65]! < r78_cross s8_143Tab s8_143Nodes[65]!.vs.toFinset y) :
    y ∈ s8_143Nodes[65]!.ys ∨ y ∈ s8_143Nodes[65]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[65]!.vs.toFinset y at hs
  rw [s8_143PackedNode65Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode65.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode65RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode65 hr s8_143PackedNode65Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode65Guard ho hs

def s8_143PackedNode66 : ScalarNode := ⟨[1,7,96],[2],[],[(49,64),(48,65)]⟩
theorem s8_143PackedNode66Eq : s8_143Nodes[66]! = s8_143PackedNode66 := rfl
theorem s8_143PackedNode66Nodup : s8_143PackedNode66.vs.Nodup := by decide +kernel
theorem s8_143PackedNode66RangeB : (s8_143PackedNode66.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode66Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[66]! s8_143Cuts[66]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode66 4 = true
  decide +kernel
theorem s8_143PackedNode66Links : r78_scalarLinks s8_143Nodes 66 = true := by decide +kernel
theorem s8_143PackedNode66Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode66 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode66Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[66]!.vs.toFinset)
    (hs : s8_143Cuts[66]! < r78_cross s8_143Tab s8_143Nodes[66]!.vs.toFinset y) :
    y ∈ s8_143Nodes[66]!.ys ∨ y ∈ s8_143Nodes[66]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[66]!.vs.toFinset y at hs
  rw [s8_143PackedNode66Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode66.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode66RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode66 hr s8_143PackedNode66Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode66Guard ho hs

def s8_143PackedNode67 : ScalarNode := ⟨[1,7,97],[],[],[]⟩
theorem s8_143PackedNode67Eq : s8_143Nodes[67]! = s8_143PackedNode67 := rfl
theorem s8_143PackedNode67Nodup : s8_143PackedNode67.vs.Nodup := by decide +kernel
theorem s8_143PackedNode67RangeB : (s8_143PackedNode67.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode67Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[67]! s8_143Cuts[67]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode67 4 = true
  decide +kernel
theorem s8_143PackedNode67Links : r78_scalarLinks s8_143Nodes 67 = true := by decide +kernel
theorem s8_143PackedNode67Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode67 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode67Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[67]!.vs.toFinset)
    (hs : s8_143Cuts[67]! < r78_cross s8_143Tab s8_143Nodes[67]!.vs.toFinset y) :
    y ∈ s8_143Nodes[67]!.ys ∨ y ∈ s8_143Nodes[67]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[67]!.vs.toFinset y at hs
  rw [s8_143PackedNode67Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode67.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode67RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode67 hr s8_143PackedNode67Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode67Guard ho hs

end SunDistinctPowers.EightLocal.R78
