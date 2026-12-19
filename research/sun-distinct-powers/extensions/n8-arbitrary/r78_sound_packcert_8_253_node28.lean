import r78_sound_packcert_8_253_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s8_253PackedNode28 : ScalarNode := ⟨[1,37,52],[145],[],[]⟩
theorem s8_253PackedNode28Eq : s8_253Nodes[28]! = s8_253PackedNode28 := rfl
theorem s8_253PackedNode28Nodup : s8_253PackedNode28.vs.Nodup := by decide +kernel
theorem s8_253PackedNode28RangeB : (s8_253PackedNode28.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode28Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[28]! s8_253Cuts[28]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode28 3 = true
  decide +kernel
theorem s8_253PackedNode28Links : r78_scalarLinks s8_253Nodes 28 = true := by decide +kernel
theorem s8_253PackedNode28Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode28 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode28Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[28]!.vs.toFinset)
    (hs : s8_253Cuts[28]! < r78_cross s8_253Tab s8_253Nodes[28]!.vs.toFinset y) :
    y ∈ s8_253Nodes[28]!.ys ∨ y ∈ s8_253Nodes[28]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[28]!.vs.toFinset y at hs
  rw [s8_253PackedNode28Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode28.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode28RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode28 hr s8_253PackedNode28Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode28Guard ho hs

def s8_253PackedNode29 : ScalarNode := ⟨[1,37,171],[2],[],[]⟩
theorem s8_253PackedNode29Eq : s8_253Nodes[29]! = s8_253PackedNode29 := rfl
theorem s8_253PackedNode29Nodup : s8_253PackedNode29.vs.Nodup := by decide +kernel
theorem s8_253PackedNode29RangeB : (s8_253PackedNode29.vs.all (fun a => decide (a < 253))) = true := by decide +kernel
theorem s8_253PackedNode29Bound : r78_exceptBoundOK s8_253Tab s8_253Nodes[29]! s8_253Cuts[29]! = true := by
  change r78_exceptBoundOK s8_253Tab s8_253PackedNode29 3 = true
  decide +kernel
theorem s8_253PackedNode29Links : r78_scalarLinks s8_253Nodes 29 = true := by decide +kernel
theorem s8_253PackedNode29Guard : r78_packExcept 253 s8_253Packed s8_253PackedNode29 3 0 253 = true := by decide +kernel
theorem s8_253PackedNode29Cov (y : Nat) (hy : y < s8_253Tab.d) (ho : y ∉ s8_253Nodes[29]!.vs.toFinset)
    (hs : s8_253Cuts[29]! < r78_cross s8_253Tab s8_253Nodes[29]!.vs.toFinset y) :
    y ∈ s8_253Nodes[29]!.ys ∨ y ∈ s8_253Nodes[29]!.children.map Prod.fst := by
  change y < 253 at hy
  change 3 < r78_cross s8_253Tab s8_253Nodes[29]!.vs.toFinset y at hs
  rw [s8_253PackedNode29Eq] at ho hs ⊢
  have hr : ∀ a ∈ s8_253PackedNode29.vs, a < s8_253Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s8_253PackedNode29RangeB a ha)
  apply r78_packExcept_spec s8_253Tab s8_253Packed s8_253PackedSpec s8_253PackedNode29 hr s8_253PackedNode29Nodup
      (P:=3) (lo:=0) (len:=253) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s8_253PackedNode29Guard ho hs

end SunDistinctPowers.EightLocal.R78
