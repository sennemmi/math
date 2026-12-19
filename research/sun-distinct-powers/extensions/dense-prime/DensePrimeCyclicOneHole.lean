import DensePrimeTwoHoleTransport
import Mathlib.Tactic.SplitIfs

/-! One omitted row and column in the even cyclic table, by two short
segments. It is independent of the field-specific Möbius construction
and is the local skeleton used by odd-index subgroup gluing. -/
namespace DensePrime.CyclicOneHole

open DensePrime.TwoHoleTransport DensePrime.PathSlots

def assign (h j : Nat) : Nat := if j<h then j else j+1

theorem col_range {h x : Nat} :
    (x<2*h ∧ x≠h ∧ x≠h) ↔ ∃ j : Fin (2*h-1), assign h j.val=x := by
  constructor
  · rintro ⟨hx,hx',_⟩
    by_cases hh : x<h
    · exact ⟨⟨x,by omega⟩,by simp [assign,hh]⟩
    · exact ⟨⟨x-1,by omega⟩,by simp [assign,show ¬x-1<h by omega]; omega⟩
  · rintro ⟨j,rfl⟩
    have := j.isLt
    unfold assign
    split <;> omega

private theorem color_formula {h j : Nat} (hj : j<2*h-1) :
    (j+assign h j)%(2*h)=(if j<h then 2*j else 2*j+1-2*h) := by
  unfold assign
  by_cases hi : j<h
  · rw [if_pos hi,if_pos hi,show j+j=2*j by omega,Nat.mod_eq_of_lt (by omega : 2*j<2*h)]
  · rw [if_neg hi,if_neg hi,show j+(j+1)=(2*j+1-2*h)+2*h by omega,
      Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 2*j+1-2*h<2*h)]

/-- The fixed skeleton uses exactly all colours other than its final odd colour. -/
theorem exact_missing_colour {h x : Nat} (hh : 0<h) :
    x<2*h-1 ↔ ∃ j : Fin (2*h-1), (j.val+assign h j.val)%(2*h)=x := by
  constructor
  · intro hx
    by_cases he : x%2=0
    · let j : Fin (2*h-1) := ⟨x/2,by omega⟩
      refine ⟨j,?_⟩
      rw [color_formula j.isLt,if_pos (by dsimp [j]; omega : j.val<h)]
      dsimp [j]
      omega
    · let j : Fin (2*h-1) := ⟨h+x/2,by omega⟩
      refine ⟨j,?_⟩
      rw [color_formula j.isLt,if_neg (by dsimp [j]; omega : ¬j.val<h)]
      dsimp [j]
      omega
  · rintro ⟨j,rfl⟩
    have := j.isLt
    rw [color_formula j.isLt]
    split <;> omega

theorem canonical_rainbow {h : Nat} (hh : 0<h) :
    Rainbow h (2*h-1) (2*h-1) h h := by
  apply rainbow_of_index (I:=Fin (2*h-1)) Fin.val (fun j => assign h j.val)
    (fun _ _ he => Fin.ext he) ?_ ?_ (fun _ => col_range) ?_
  · intro i j e
    apply Fin.ext
    change assign h i.val = assign h j.val at e
    unfold assign at e
    split_ifs at e <;> omega
  · intro x
    constructor
    · rintro ⟨hx,hn,_⟩
      exact ⟨⟨x,by omega⟩,rfl⟩
    · rintro ⟨j,rfl⟩
      have := j.isLt
      omega
  · intro i j e
    apply Fin.ext
    change (i.val+assign h i.val)%(2*h)=(j.val+assign h j.val)%(2*h) at e
    rw [color_formula i.isLt,color_formula j.isLt] at e
    split_ifs at e <;> omega

/-- Every one-hole choice on both sides of the even cyclic table. -/
theorem one_hole_even_cyclic {h : Nat} (hh : 0<h) (a b : ZMod (2*h)) :
    Matching (·+·) a a b b := by
  have r := residue_matching (h:=h) (a:=2*h-1) (b:=2*h-1) (d:=h) (e:=h)
    (by omega) (by omega) (by omega) (by omega) (canonical_rainbow hh)
  have t := translate (a-((2*h-1:Nat):ZMod (2*h))) (b-(h:ZMod (2*h))) r
  convert t using 1 <;> abel

#print axioms exact_missing_colour
#print axioms canonical_rainbow
#print axioms one_hole_even_cyclic

end DensePrime.CyclicOneHole
