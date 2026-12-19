import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode10 : ScalarNode := ⟨[1,43,72],[],[],[]⟩
theorem s7_209PackedNode10Eq : s7_209Nodes[10]! = s7_209PackedNode10 := rfl
theorem s7_209PackedNode10Nodup : s7_209PackedNode10.vs.Nodup := by decide +kernel
theorem s7_209PackedNode10RangeB : (s7_209PackedNode10.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode10Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[10]! s7_209Cuts[10]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode10 4 = true
  decide +kernel
theorem s7_209PackedNode10Links : r78_scalarLinks s7_209Nodes 10 = true := by decide +kernel
theorem s7_209PackedNode10Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode10 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode10Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[10]!.vs.toFinset)
    (hs : s7_209Cuts[10]! < r78_cross s7_209Tab s7_209Nodes[10]!.vs.toFinset y) :
    y ∈ s7_209Nodes[10]!.ys ∨ y ∈ s7_209Nodes[10]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[10]!.vs.toFinset y at hs
  rw [s7_209PackedNode10Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode10.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode10RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode10 hr s7_209PackedNode10Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode10Guard ho hs

def s7_209PackedNode11 : ScalarNode := ⟨[1,43,108],[],[],[]⟩
theorem s7_209PackedNode11Eq : s7_209Nodes[11]! = s7_209PackedNode11 := rfl
theorem s7_209PackedNode11Nodup : s7_209PackedNode11.vs.Nodup := by decide +kernel
theorem s7_209PackedNode11RangeB : (s7_209PackedNode11.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode11Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[11]! s7_209Cuts[11]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode11 4 = true
  decide +kernel
theorem s7_209PackedNode11Links : r78_scalarLinks s7_209Nodes 11 = true := by decide +kernel
theorem s7_209PackedNode11Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode11 4 0 209 = true := by decide +kernel
theorem s7_209PackedNode11Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[11]!.vs.toFinset)
    (hs : s7_209Cuts[11]! < r78_cross s7_209Tab s7_209Nodes[11]!.vs.toFinset y) :
    y ∈ s7_209Nodes[11]!.ys ∨ y ∈ s7_209Nodes[11]!.children.map Prod.fst := by
  change y < 209 at hy
  change 4 < r78_cross s7_209Tab s7_209Nodes[11]!.vs.toFinset y at hs
  rw [s7_209PackedNode11Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode11.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode11RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode11 hr s7_209PackedNode11Nodup
      (P:=4) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode11Guard ho hs

end SunDistinctPowers.EightLocal.R78
