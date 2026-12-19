import r78_sound_packcert_8_143_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_143PackedNode16 : ScalarNode := ⟨[1,3,73,82],[108,72,6],[],[(2,15)]⟩
theorem s8_143PackedNode16Eq : s8_143Nodes[16]! = s8_143PackedNode16 := rfl
theorem s8_143PackedNode16Nodup : s8_143PackedNode16.vs.Nodup := by decide +kernel
theorem s8_143PackedNode16RangeB : (s8_143PackedNode16.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode16Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[16]! s8_143Cuts[16]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode16 5 = true
  decide +kernel
theorem s8_143PackedNode16Links : r78_scalarLinks s8_143Nodes 16 = true := by decide +kernel
theorem s8_143PackedNode16Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode16 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode16Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[16]!.vs.toFinset)
    (hs : s8_143Cuts[16]! < r78_cross s8_143Tab s8_143Nodes[16]!.vs.toFinset y) :
    y ∈ s8_143Nodes[16]!.ys ∨ y ∈ s8_143Nodes[16]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[16]!.vs.toFinset y at hs
  rw [s8_143PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode16.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode16 hr s8_143PackedNode16Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode16Guard ho hs

def s8_143PackedNode17 : ScalarNode := ⟨[1,3,82],[2],[],[(73,16)]⟩
theorem s8_143PackedNode17Eq : s8_143Nodes[17]! = s8_143PackedNode17 := rfl
theorem s8_143PackedNode17Nodup : s8_143PackedNode17.vs.Nodup := by decide +kernel
theorem s8_143PackedNode17RangeB : (s8_143PackedNode17.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode17Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[17]! s8_143Cuts[17]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode17 4 = true
  decide +kernel
theorem s8_143PackedNode17Links : r78_scalarLinks s8_143Nodes 17 = true := by decide +kernel
theorem s8_143PackedNode17Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode17 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode17Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[17]!.vs.toFinset)
    (hs : s8_143Cuts[17]! < r78_cross s8_143Tab s8_143Nodes[17]!.vs.toFinset y) :
    y ∈ s8_143Nodes[17]!.ys ∨ y ∈ s8_143Nodes[17]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[17]!.vs.toFinset y at hs
  rw [s8_143PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode17.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode17 hr s8_143PackedNode17Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode17Guard ho hs

def s8_143PackedNode18 : ScalarNode := ⟨[1,3,90],[108],[],[]⟩
theorem s8_143PackedNode18Eq : s8_143Nodes[18]! = s8_143PackedNode18 := rfl
theorem s8_143PackedNode18Nodup : s8_143PackedNode18.vs.Nodup := by decide +kernel
theorem s8_143PackedNode18RangeB : (s8_143PackedNode18.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode18Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[18]! s8_143Cuts[18]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode18 4 = true
  decide +kernel
theorem s8_143PackedNode18Links : r78_scalarLinks s8_143Nodes 18 = true := by decide +kernel
theorem s8_143PackedNode18Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode18 4 0 143 = true := by decide +kernel
theorem s8_143PackedNode18Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[18]!.vs.toFinset)
    (hs : s8_143Cuts[18]! < r78_cross s8_143Tab s8_143Nodes[18]!.vs.toFinset y) :
    y ∈ s8_143Nodes[18]!.ys ∨ y ∈ s8_143Nodes[18]!.children.map Prod.fst := by
  change y < 143 at hy
  change 4 < r78_cross s8_143Tab s8_143Nodes[18]!.vs.toFinset y at hs
  rw [s8_143PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode18.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode18 hr s8_143PackedNode18Nodup
      (P:=4) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode18Guard ho hs

def s8_143PackedNode19 : ScalarNode := ⟨[1,3,108,126],[73,72],[],[]⟩
theorem s8_143PackedNode19Eq : s8_143Nodes[19]! = s8_143PackedNode19 := rfl
theorem s8_143PackedNode19Nodup : s8_143PackedNode19.vs.Nodup := by decide +kernel
theorem s8_143PackedNode19RangeB : (s8_143PackedNode19.vs.all (fun a => decide (a < 143))) = true := by decide +kernel
theorem s8_143PackedNode19Bound : r78_exceptBoundOK s8_143Tab s8_143Nodes[19]! s8_143Cuts[19]! = true := by
  change r78_exceptBoundOK s8_143Tab s8_143PackedNode19 5 = true
  decide +kernel
theorem s8_143PackedNode19Links : r78_scalarLinks s8_143Nodes 19 = true := by decide +kernel
theorem s8_143PackedNode19Guard : r78_packExcept 143 s8_143Packed s8_143PackedNode19 5 0 143 = true := by decide +kernel
theorem s8_143PackedNode19Cov (y : Nat) (hy : y < s8_143Tab.d) (ho : y ∉ s8_143Nodes[19]!.vs.toFinset)
    (hs : s8_143Cuts[19]! < r78_cross s8_143Tab s8_143Nodes[19]!.vs.toFinset y) :
    y ∈ s8_143Nodes[19]!.ys ∨ y ∈ s8_143Nodes[19]!.children.map Prod.fst := by
  change y < 143 at hy
  change 5 < r78_cross s8_143Tab s8_143Nodes[19]!.vs.toFinset y at hs
  rw [s8_143PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_143PackedNode19.vs, a < s8_143Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_143PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_143Tab s8_143Packed s8_143PackedSpec s8_143PackedNode19 hr s8_143PackedNode19Nodup
      (P:=5) (lo:=0) (len:=143) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_143PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
