import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-! Odd-base Hamilton paths with a unit difference: all their vertices
and both sets of projected colours are certified. This does not
implement the nonunit Chinese-remainder block paths or their lifts. -/
namespace DensePrime.OddUnitPath

def V {h : Nat} (start : ZMod h) (step : (ZMod h)ˣ) (j : Nat) : ZMod h :=
  start+(j : ZMod h)*(step : ZMod h)

private theorem cancel_unit {R : Type*} [CommRing R] (v : Rˣ) {x y : R}
    (h : x*(v:R)=y*(v:R)) : x=y := by
  have hv : (v:R)*(↑v⁻¹:R)=1 := by simp
  have hh := congrArg (fun x : R => x*(↑v⁻¹:R)) h
  simpa only [mul_assoc,hv,mul_one] using hh

private theorem cancel_two {h : Nat} (ho : h%2=1) {x y : ZMod h}
    (he : 2*x=2*y) : x=y := by
  let n := (h+1)/2
  have hn : 2*n=h+1 := by dsimp [n]; omega
  have hu : (n:ZMod h)*2=1 := by
    have heq := congrArg (fun z : Nat => (z:ZMod h)) hn
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,
      zero_add,mul_comm] using heq
  have eq := congrArg (fun z : ZMod h => (n:ZMod h)*z) he
  simpa only [← mul_assoc,hu,one_mul] using eq

theorem vertices_bijective {h : Nat} [NeZero h] (a : ZMod h) (u : (ZMod h)ˣ) :
    Function.Bijective (fun j : Fin h => V a u j.val) := by
  constructor
  · intro i j hEq
    change V a u i.val = V a u j.val at hEq
    unfold V at hEq
    have he : (i.val : ZMod h) = j.val := cancel_unit u (add_left_cancel hEq)
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at hv
    exact Fin.ext hv
  · intro x
    let z : ZMod h := (x-a)*(↑u⁻¹:ZMod h)
    refine ⟨⟨z.val,ZMod.val_lt z⟩,?_⟩
    have hu : (↑u⁻¹:ZMod h)*(u:ZMod h)=1 := by simp
    change a+(z.val:ZMod h)*(u:ZMod h)=x
    rw [ZMod.natCast_zmod_val,show z=(x-a)*(↑u⁻¹:ZMod h) by rfl,mul_assoc,hu,mul_one]
    ring

theorem vertex_succ {h : Nat} (a : ZMod h) (u : (ZMod h)ˣ) (j : Nat) :
    V a u (j+1)=V a u j+(u:ZMod h) := by unfold V; push_cast; ring

theorem vertex_last {h : Nat} [NeZero h] (a : ZMod h) (u : (ZMod h)ˣ) :
    V a u (h-1)=a-(u:ZMod h) := by
  have hz : ((h-1:Nat) : ZMod h) = -1 := by
    have hh : h-1+1=h := by have := NeZero.ne h; omega
    have he := congrArg (fun k : Nat => (k:ZMod h)) hh
    simp only [Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at he
    linear_combination he
  unfold V
  rw [hz,neg_mul,one_mul,sub_eq_add_neg]

/-- Both projected colour sequences are injective on the full cyclic
list of indices; the actual path deletes only the last edge. -/
theorem projected_colours {h : Nat} [NeZero h] (hh : h%2=1)
    (a : ZMod h) (u : (ZMod h)ˣ) :
    Function.Injective (fun j : Fin h => V a u j.val+V a u j.val) ∧
    Function.Injective (fun j : Fin h => V a u j.val+V a u (j.val+1)) := by
  have hi := (vertices_bijective a u).1
  constructor
  · intro i j he
    apply hi
    apply cancel_two hh
    simpa only [two_mul] using he
  · intro i j he
    change V a u i.val+V a u (i.val+1)=V a u j.val+V a u (j.val+1) at he
    have ht : V a u i.val+V a u i.val = V a u j.val+V a u j.val := by
      rw [vertex_succ,vertex_succ,← add_assoc,← add_assoc] at he
      exact add_right_cancel he
    apply hi
    apply cancel_two hh
    simpa only [two_mul] using ht

/-- If the path starts at d and the unit step is d−a, its terminal
vertex is a, and the deleted closing edge has colour a+d. -/
theorem endpoints_and_deleted_colour {h : Nat} [NeZero h]
    (a d : ZMod h) (u : (ZMod h)ˣ) (hu : (u : ZMod h)=d-a) :
    V d u 0=d ∧ V d u (h-1)=a ∧ V d u (h-1)+V d u ((h-1)+1)=a+d := by
  have hend : V d u (h-1)=a := by rw [vertex_last,hu]; ring
  refine ⟨by simp [V],hend,?_⟩
  rw [vertex_succ,hend,hu]
  ring

/-- The shift matching projected edge colours to diagonal colours crosses
every interior cut. This is an arithmetic lemma for the odd-base lift. -/
theorem matching_indices_cross {h c : Nat} (hh : h%2=1) (hc₀ : 0<c) (hc₁ : c<h-1) :
    ∃ i j, i<h-1 ∧ j<h ∧ j≠c ∧
      ((i<c ∧ c<j) ∨ (c ≤ i ∧ j<c)) ∧ (i+(h+1)/2)%h=j := by
  let s := (h+1)/2
  have hs : h+1=2*s := by dsimp [s]; omega
  by_cases hc : c<s
  · refine ⟨0,s,by omega,by omega,by omega,Or.inl ⟨hc₀,hc⟩,?_⟩
    change (0+s)%h=s
    simp [Nat.mod_eq_of_lt (by omega : s<h)]
  · let j := c+s-h
    refine ⟨c,j,hc₁,by dsimp [j]; omega,by dsimp [j]; omega,
      Or.inr ⟨le_rfl,by dsimp [j]; omega⟩,?_⟩
    have he : c+s=j+h := by dsimp [j]; omega
    have hj : j<h := by dsimp [j]; omega
    change (c+s)%h=j
    rw [he,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hj]

#print axioms vertices_bijective
#print axioms projected_colours
#print axioms endpoints_and_deleted_colour
#print axioms matching_indices_cross

end DensePrime.OddUnitPath
