import r78_sound_packcert_7_209_data
namespace SunDistinctPowers.EightLocal.R78
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
def s7_209PackedNode12 : ScalarNode := ⟨[1,54,90],[108,106,105,36],[],[]⟩
theorem s7_209PackedNode12Eq : s7_209Nodes[12]! = s7_209PackedNode12 := rfl
theorem s7_209PackedNode12Nodup : s7_209PackedNode12.vs.Nodup := by decide +kernel
theorem s7_209PackedNode12RangeB : (s7_209PackedNode12.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode12Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[12]! s7_209Cuts[12]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode12 3 = true
  decide +kernel
theorem s7_209PackedNode12Links : r78_scalarLinks s7_209Nodes 12 = true := by decide +kernel
theorem s7_209PackedNode12Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode12 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode12Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[12]!.vs.toFinset)
    (hs : s7_209Cuts[12]! < r78_cross s7_209Tab s7_209Nodes[12]!.vs.toFinset y) :
    y ∈ s7_209Nodes[12]!.ys ∨ y ∈ s7_209Nodes[12]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[12]!.vs.toFinset y at hs
  rw [s7_209PackedNode12Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode12.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode12RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode12 hr s7_209PackedNode12Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode12Guard ho hs

def s7_209PackedNode13 : ScalarNode := ⟨[1,54,126],[108,106,105,36],[],[]⟩
theorem s7_209PackedNode13Eq : s7_209Nodes[13]! = s7_209PackedNode13 := rfl
theorem s7_209PackedNode13Nodup : s7_209PackedNode13.vs.Nodup := by decide +kernel
theorem s7_209PackedNode13RangeB : (s7_209PackedNode13.vs.all (fun a => decide (a < 209))) = true := by decide +kernel
theorem s7_209PackedNode13Bound : r78_exceptBoundOK s7_209Tab s7_209Nodes[13]! s7_209Cuts[13]! = true := by
  change r78_exceptBoundOK s7_209Tab s7_209PackedNode13 3 = true
  decide +kernel
theorem s7_209PackedNode13Links : r78_scalarLinks s7_209Nodes 13 = true := by decide +kernel
theorem s7_209PackedNode13Guard : r78_packExcept 209 s7_209Packed s7_209PackedNode13 3 0 209 = true := by decide +kernel
theorem s7_209PackedNode13Cov (y : Nat) (hy : y < s7_209Tab.d) (ho : y ∉ s7_209Nodes[13]!.vs.toFinset)
    (hs : s7_209Cuts[13]! < r78_cross s7_209Tab s7_209Nodes[13]!.vs.toFinset y) :
    y ∈ s7_209Nodes[13]!.ys ∨ y ∈ s7_209Nodes[13]!.children.map Prod.fst := by
  change y < 209 at hy
  change 3 < r78_cross s7_209Tab s7_209Nodes[13]!.vs.toFinset y at hs
  rw [s7_209PackedNode13Eq] at ho hs ⊢
  have hr : ∀ a ∈ s7_209PackedNode13.vs, a < s7_209Tab.d := fun a ha =>
    of_decide_eq_true (List.all_eq_true.mp s7_209PackedNode13RangeB a ha)
  apply r78_packExcept_spec s7_209Tab s7_209Packed s7_209PackedSpec s7_209PackedNode13 hr s7_209PackedNode13Nodup
      (P:=3) (lo:=0) (len:=209) (y:=y) ⟨Nat.zero_le y,by simpa using hy⟩
      s7_209PackedNode13Guard ho hs

end SunDistinctPowers.EightLocal.R78
