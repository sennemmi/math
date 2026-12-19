import r78_sound_packcert_8_187_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_187PackedNode16 : ScalarNode := ⟨[1,4,32,126],[63,8,2],[],[]⟩
theorem s8_187PackedNode16Eq : s8_187Nodes[16]! = s8_187PackedNode16 := rfl
theorem s8_187PackedNode16Nodup : s8_187PackedNode16.vs.Nodup := by decide +kernel
theorem s8_187PackedNode16RangeB : (s8_187PackedNode16.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode16Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[16]! s8_187Cuts[16]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode16 5 = true
  decide +kernel
theorem s8_187PackedNode16Links : r78_scalarLinks s8_187Nodes 16 = true := by decide +kernel
theorem s8_187PackedNode16Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode16 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode16Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[16]!.vs.toFinset)
    (hs : s8_187Cuts[16]! < r78_cross s8_187Tab s8_187Nodes[16]!.vs.toFinset y) :
    y ∈ s8_187Nodes[16]!.ys ∨ y ∈ s8_187Nodes[16]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[16]!.vs.toFinset y at hs
  rw [s8_187PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode16.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode16 hr s8_187PackedNode16Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode16Guard ho hs

def s8_187PackedNode17 : ScalarNode := ⟨[1,4,32],[8],[],[(126,16)]⟩
theorem s8_187PackedNode17Eq : s8_187Nodes[17]! = s8_187PackedNode17 := rfl
theorem s8_187PackedNode17Nodup : s8_187PackedNode17.vs.Nodup := by decide +kernel
theorem s8_187PackedNode17RangeB : (s8_187PackedNode17.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode17Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[17]! s8_187Cuts[17]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode17 4 = true
  decide +kernel
theorem s8_187PackedNode17Links : r78_scalarLinks s8_187Nodes 17 = true := by decide +kernel
theorem s8_187PackedNode17Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode17 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode17Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[17]!.vs.toFinset)
    (hs : s8_187Cuts[17]! < r78_cross s8_187Tab s8_187Nodes[17]!.vs.toFinset y) :
    y ∈ s8_187Nodes[17]!.ys ∨ y ∈ s8_187Nodes[17]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[17]!.vs.toFinset y at hs
  rw [s8_187PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode17.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode17 hr s8_187PackedNode17Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode17Guard ho hs

def s8_187PackedNode18 : ScalarNode := ⟨[1,4,94,117],[156,47,3,2],[],[]⟩
theorem s8_187PackedNode18Eq : s8_187Nodes[18]! = s8_187PackedNode18 := rfl
theorem s8_187PackedNode18Nodup : s8_187PackedNode18.vs.Nodup := by decide +kernel
theorem s8_187PackedNode18RangeB : (s8_187PackedNode18.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode18Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[18]! s8_187Cuts[18]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode18 5 = true
  decide +kernel
theorem s8_187PackedNode18Links : r78_scalarLinks s8_187Nodes 18 = true := by decide +kernel
theorem s8_187PackedNode18Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode18 5 0 187 = true := by decide +kernel
theorem s8_187PackedNode18Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[18]!.vs.toFinset)
    (hs : s8_187Cuts[18]! < r78_cross s8_187Tab s8_187Nodes[18]!.vs.toFinset y) :
    y ∈ s8_187Nodes[18]!.ys ∨ y ∈ s8_187Nodes[18]!.children.map Prod.fst := by
  change y < 187 at hy
  change 5 < r78_cross s8_187Tab s8_187Nodes[18]!.vs.toFinset y at hs
  rw [s8_187PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode18.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode18 hr s8_187PackedNode18Nodup
      (P:=5) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode18Guard ho hs

def s8_187PackedNode19 : ScalarNode := ⟨[1,4,117],[3],[],[(94,18)]⟩
theorem s8_187PackedNode19Eq : s8_187Nodes[19]! = s8_187PackedNode19 := rfl
theorem s8_187PackedNode19Nodup : s8_187PackedNode19.vs.Nodup := by decide +kernel
theorem s8_187PackedNode19RangeB : (s8_187PackedNode19.vs.all (fun a => decide (a < 187))) = true := by decide +kernel
theorem s8_187PackedNode19Bound : r78_exceptBoundOK s8_187Tab s8_187Nodes[19]! s8_187Cuts[19]! = true := by
  change r78_exceptBoundOK s8_187Tab s8_187PackedNode19 4 = true
  decide +kernel
theorem s8_187PackedNode19Links : r78_scalarLinks s8_187Nodes 19 = true := by decide +kernel
theorem s8_187PackedNode19Guard : r78_packExcept 187 s8_187Packed s8_187PackedNode19 4 0 187 = true := by decide +kernel
theorem s8_187PackedNode19Cov (y : Nat) (hy : y < s8_187Tab.d) (ho : y ∉ s8_187Nodes[19]!.vs.toFinset)
    (hs : s8_187Cuts[19]! < r78_cross s8_187Tab s8_187Nodes[19]!.vs.toFinset y) :
    y ∈ s8_187Nodes[19]!.ys ∨ y ∈ s8_187Nodes[19]!.children.map Prod.fst := by
  change y < 187 at hy
  change 4 < r78_cross s8_187Tab s8_187Nodes[19]!.vs.toFinset y at hs
  rw [s8_187PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_187PackedNode19.vs, a < s8_187Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_187PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_187Tab s8_187Packed s8_187PackedSpec s8_187PackedNode19 hr s8_187PackedNode19Nodup
      (P:=4) (lo:=0) (len:=187) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_187PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
