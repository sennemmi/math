import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Lean.Elab.Tactic.Omega

namespace DensePrime.F2SmallHoles

abbrev Vec (d : Nat) := Fin (d+2) → ZMod 2

private def first (d : Nat) : Fin (d+2) := ⟨0, by omega⟩
private def second (d : Nat) : Fin (d+2) := ⟨1, by omega⟩
private def prev {d : Nat} (i : Fin (d+2)) : Fin (d+2) := ⟨i.val-1, by omega⟩

/-- Companion template: shift the basis, except the last basis vector goes
to the sum of the first two. Dimension is d+2. -/
def T {d : Nat} (x : Vec d) (i : Fin (d+2)) : ZMod 2 :=
  if i.val = 0 then x (Fin.last (d+1))
  else if i.val = 1 then x (first d) + x (Fin.last (d+1))
  else x (prev i)

def colour {d : Nat} (x : Vec d) : Vec d := x + T x

private theorem two_zero (a : ZMod 2) : a+a=0 := by
  have ht : (2:ZMod 2) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

private theorem eq_of_add_zero {a b : ZMod 2} (h : a+b=0) : a=b := by
  calc
    a = a+0 := by simp
    _ = a+(a+b) := by rw [h]
    _ = b := by rw [← add_assoc,two_zero,zero_add]

private theorem T_add {d : Nat} (x y : Vec d) : T (x+y) = T x + T y := by
  funext i
  by_cases h0 : i.val=0 <;> by_cases h1 : i.val=1 <;>
    simp [T,h0,h1,Pi.add_apply] <;> abel

private theorem T_zero (d : Nat) : T (0 : Vec d) = 0 := by
  funext i
  by_cases h0 : i.val=0 <;> by_cases h1 : i.val=1 <;> simp [T,h0,h1]

theorem T_injective (d : Nat) : Function.Injective (T (d:=d)) := by
  intro x y he
  have hl : x (Fin.last (d+1)) = y (Fin.last (d+1)) := by
    simpa [T,first] using congrFun he (first d)
  have hf : x (first d) = y (first d) := by
    apply add_right_cancel (b := y (Fin.last (d+1)))
    simpa [T,second,hl] using congrFun he (second d)
  funext i
  by_cases h0 : i.val = 0
  · have e : i = first d := Fin.ext h0
    simpa [e] using hf
  · by_cases hlast : i.val+1 < d+2
    · let j : Fin (d+2) := ⟨i.val+1,hlast⟩
      have hj0 : j.val ≠ 0 := by dsimp [j]; omega
      have hj1 : j.val ≠ 1 := by dsimp [j]; omega
      have hprev : prev j = i := by apply Fin.ext; simp [prev,j]
      simpa [T,hj0,hj1,hprev] using congrFun he j
    · have e : i = Fin.last (d+1) := by apply Fin.ext; simp; omega
      simpa [e] using hl

private theorem colour_add {d : Nat} (x y : Vec d) :
    colour (x+y) = colour x + colour y := by
  unfold colour
  rw [T_add]
  abel

private theorem colour_kernel {d : Nat} {x : Vec d} (hz : colour x = 0) : x = 0 := by
  have h0 : x (first d) + x (Fin.last (d+1)) = 0 := by
    simpa [colour,T,first] using congrFun hz (first d)
  have h0' := eq_of_add_zero h0
  have h1 : x (second d) = 0 := by
    simpa [colour,T,second,h0',two_zero] using congrFun hz (second d)
  have tail : ∀ m (hm : m+1 < d+2), x ⟨m+1,hm⟩ = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm
      exact h1
    | succ m ih =>
      intro hm
      let j : Fin (d+2) := ⟨m+1+1,hm⟩
      have h0j : j.val ≠ 0 := by dsimp [j]; omega
      have h1j : j.val ≠ 1 := by dsimp [j]; omega
      have hp : prev j = ⟨m+1,by omega⟩ := by apply Fin.ext; simp [prev,j]
      have hpz : x (prev j) = 0 := by rw [hp]; exact ih (by omega)
      simpa [colour,T,h0j,h1j,hpz] using congrFun hz j
  have hlast : x (Fin.last (d+1)) = 0 := tail d (by omega)
  funext i
  by_cases h : i.val = 0
  · have e : i = first d := Fin.ext h
    simpa [e,hlast] using h0'
  · have e : i = ⟨(i.val-1)+1,by omega⟩ := by apply Fin.ext; simp; omega
    rw [e]
    exact tail (i.val-1) (by omega)

theorem colour_injective (d : Nat) : Function.Injective (colour (d:=d)) := by
  intro x y he
  have hz : colour (x+y) = 0 := by
    rw [colour_add,he]
    funext i
    exact two_zero _
  have hxy := colour_kernel hz
  funext i
  exact eq_of_add_zero (congrFun hxy i)

theorem both_bijective (d : Nat) :
    Function.Bijective (T (d:=d)) ∧ Function.Bijective (colour (d:=d)) :=
  ⟨⟨T_injective d, Finite.surjective_of_injective (T_injective d)⟩,
   ⟨colour_injective d, Finite.surjective_of_injective (colour_injective d)⟩⟩

/-- Translate the template to match arbitrary specified missing vertices. -/
theorem oneHole {d : Nat} (a b : Vec d) :
    ∃ f : {x : Vec d // x ≠ a} → {x : Vec d // x ≠ b},
      Function.Bijective f ∧ Function.Injective (fun x => x.val + (f x).val) := by
  let f : Vec d → Vec d := fun x => b + T (x-a)
  have fa : f a = b := by simp [f,T_zero]
  have hf : Function.Injective f := by
    intro x y eq
    have hxy : x-a = y-a := T_injective d (add_left_cancel eq)
    simpa using congrArg (fun z => z+a) hxy
  let g : {x : Vec d // x ≠ a} → {x : Vec d // x ≠ b} :=
    fun x => ⟨f x.val, fun eq => x.property (hf (eq.trans fa.symm))⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x y h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective hf y.val
    refine ⟨⟨x,?_⟩, Subtype.ext hx⟩
    intro e
    exact y.property (hx.symm.trans (e ▸ fa))
  · intro x y he
    have claim (v : Vec d) : v+f v = colour (v-a)+(a+b) := by
      dsimp [f,colour]
      abel
    change x.val+f x.val = y.val+f y.val at he
    rw [claim,claim] at he
    have hxy := colour_injective d (add_right_cancel he)
    exact Subtype.ext (by simpa using congrArg (fun z => z+a) hxy)

#print axioms both_bijective
#print axioms oneHole

end DensePrime.F2SmallHoles
