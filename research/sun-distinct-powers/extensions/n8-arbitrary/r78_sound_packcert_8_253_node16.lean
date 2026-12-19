import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode16 : ScalarNode := ⟨[1,8,43],[170,6,4,2],[],[]⟩
theorem s8_253PackedNode16Eq : s8_253Nodes[16]! = s8_253PackedNode16 := rfl
theorem s8_253PackedNode16Nodup : s8_253PackedNode16.vs.Nodup := by decide +kernel
theorem s8_253PackedNode16RangeB : (s8_253PackedNode16.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode16Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[16]! s8_253Cuts[16]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode16 3 = true
  decide +kernel
theorem s8_253PackedNode16Links : r78_scalarLinks s8_253Nodes 16 = true := by decide +kernel
theorem s8_253PackedNode16Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode16 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode16Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[16]!.vs.toFinset)
    (hs : s8_253Cuts[16]! < r78_cross s8_253Tab s8_253Nodes[16]!.vs.toFinset y) :
    y ∈ s8_253Nodes[16]!.ys ∨ y ∈ s8_253Nodes[16]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[16]!.vs.toFinset y at hs
  rw [s8_253PackedNode16Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode16.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode16RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode16 hr s8_253PackedNode16Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode16Guard ho hs

def s8_253PackedNode17 : ScalarNode := ⟨[1,8,32,64,127,190],[95],[],[]⟩
theorem s8_253PackedNode17Eq : s8_253Nodes[17]! = s8_253PackedNode17 := rfl
theorem s8_253PackedNode17Nodup : s8_253PackedNode17.vs.Nodup := by decide +kernel
theorem s8_253PackedNode17RangeB : (s8_253PackedNode17.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode17Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[17]! s8_253Cuts[17]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode17 9 = true
  decide +kernel
theorem s8_253PackedNode17Links : r78_scalarLinks s8_253Nodes 17 = true := by decide +kernel
theorem s8_253PackedNode17Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode17 9 0 253 = true := by decide +kernel
theorem s8_253PackedNode17Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[17]!.vs.toFinset)
    (hs : s8_253Cuts[17]! < r78_cross s8_253Tab s8_253Nodes[17]!.vs.toFinset y) :
    y ∈ s8_253Nodes[17]!.ys ∨ y ∈ s8_253Nodes[17]!.children.map Prod.fst := by
  change y < 253 at hy
  change 9 < r78_cross s8_253Tab s8_253Nodes[17]!.vs.toFinset y at hs
  rw [s8_253PackedNode17Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode17.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode17RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode17 hr s8_253PackedNode17Nodup
      (P:=9) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode17Guard ho hs

def s8_253PackedNode18 : ScalarNode := ⟨[1,8,32,64,190],[95,16,128],[],[(127,17)]⟩
theorem s8_253PackedNode18Eq : s8_253Nodes[18]! = s8_253PackedNode18 := rfl
theorem s8_253PackedNode18Nodup : s8_253PackedNode18.vs.Nodup := by decide +kernel
theorem s8_253PackedNode18RangeB : (s8_253PackedNode18.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode18Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[18]! s8_253Cuts[18]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode18 6 = true
  decide +kernel
theorem s8_253PackedNode18Links : r78_scalarLinks s8_253Nodes 18 = true := by decide +kernel
theorem s8_253PackedNode18Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode18 6 0 253 = true := by decide +kernel
theorem s8_253PackedNode18Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[18]!.vs.toFinset)
    (hs : s8_253Cuts[18]! < r78_cross s8_253Tab s8_253Nodes[18]!.vs.toFinset y) :
    y ∈ s8_253Nodes[18]!.ys ∨ y ∈ s8_253Nodes[18]!.children.map Prod.fst := by
  change y < 253 at hy
  change 6 < r78_cross s8_253Tab s8_253Nodes[18]!.vs.toFinset y at hs
  rw [s8_253PackedNode18Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode18.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode18RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode18 hr s8_253PackedNode18Nodup
      (P:=6) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode18Guard ho hs

def s8_253PackedNode19 : ScalarNode := ⟨[1,8,64,190],[127,95,16,2],[],[(32,18)]⟩
theorem s8_253PackedNode19Eq : s8_253Nodes[19]! = s8_253PackedNode19 := rfl
theorem s8_253PackedNode19Nodup : s8_253PackedNode19.vs.Nodup := by decide +kernel
theorem s8_253PackedNode19RangeB : (s8_253PackedNode19.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode19Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[19]! s8_253Cuts[19]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode19 5 = true
  decide +kernel
theorem s8_253PackedNode19Links : r78_scalarLinks s8_253Nodes 19 = true := by decide +kernel
theorem s8_253PackedNode19Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode19 5 0 253 = true := by decide +kernel
theorem s8_253PackedNode19Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[19]!.vs.toFinset)
    (hs : s8_253Cuts[19]! < r78_cross s8_253Tab s8_253Nodes[19]!.vs.toFinset y) :
    y ∈ s8_253Nodes[19]!.ys ∨ y ∈ s8_253Nodes[19]!.children.map Prod.fst := by
  change y < 253 at hy
  change 5 < r78_cross s8_253Tab s8_253Nodes[19]!.vs.toFinset y at hs
  rw [s8_253PackedNode19Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode19.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode19RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode19 hr s8_253PackedNode19Nodup
      (P:=5) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode19Guard ho hs

end SunDistinctPowers.EightLocal.R78
