import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! The first projected column permutation for the congruent-mod-4
case. This is the actual two-chain rotation, with inverse and exact
midpoint defect at its two crossing edges. -/
namespace DensePrime.EvenModFourRotation

def evenChain (a u x : Nat) : Prop := a≤x ∧ x≤u ∧ x%2=a%2
def oddChain (a u x : Nat) : Prop := a+1≤x ∧ x≤u+1 ∧ x%2≠a%2

-- These are computable integer predicates, not classical tests.
instance (a u x : Nat) : Decidable (evenChain a u x) := by
  unfold evenChain
  infer_instance
instance (a u x : Nat) : Decidable (oddChain a u x) := by
  unfold oddChain
  infer_instance

def rotate (a u x : Nat) : Nat :=
  if x=u then u+1 else if x=a+1 then a else
    if evenChain a u x then x+2 else if oddChain a u x then x-2 else x

def undo (a u y : Nat) : Nat :=
  if y=u+1 then u else if y=a then a+1 else
    if evenChain a u y then y-2 else if oddChain a u y then y+2 else y

private theorem even_dec (a u x : Nat) : evenChain a u x ↔ a≤x ∧ x≤u ∧ x%2=a%2 := Iff.rfl
private theorem odd_dec (a u x : Nat) : oddChain a u x ↔ a+1≤x ∧ x≤u+1 ∧ x%2≠a%2 := Iff.rfl

theorem rotate_undo {a u y : Nat} (hu : a+2≤u) (hp : u%2=a%2) :
    rotate a u (undo a u y)=y := by
  unfold undo
  split_ifs with H₁ H₂ H₃ H₄
  · simp [rotate,H₁]
  · simp [rotate,H₂,show a+1≠u by omega]
  · rw [even_dec] at H₃
    have h₁ : y-2≠u := by omega
    have h₂ : y-2≠a+1 := by omega
    have h₃ : evenChain a u (y-2) := by rw [even_dec]; omega
    simp only [rotate,if_neg h₁,if_neg h₂,if_pos h₃]
    omega
  · rw [odd_dec] at H₄
    have h₁ : y+2≠u := by omega
    have h₂ : y+2≠a+1 := by omega
    have h₃ : ¬evenChain a u (y+2) := by rw [even_dec]; omega
    have h₄ : oddChain a u (y+2) := by rw [odd_dec]; omega
    simp [rotate,h₁,h₂,h₃,h₄]
  · rw [even_dec] at H₃
    rw [odd_dec] at H₄
    have h₁ : y≠u := by omega
    have h₂ : y≠a+1 := by omega
    simp only [rotate,if_neg h₁,if_neg h₂,if_neg (fun hE => H₃ ((even_dec _ _ _).mp hE)),
      if_neg (fun hO => H₄ ((odd_dec _ _ _).mp hO))]

theorem undo_rotate {a u x : Nat} (hu : a+2≤u) (hp : u%2=a%2) :
    undo a u (rotate a u x)=x := by
  unfold rotate
  split_ifs with H₁ H₂ H₃ H₄
  · simp [undo,H₁]
  · simp [undo,H₂,show a≠u+1 by omega]
  · rw [even_dec] at H₃
    have h₁ : x+2≠u+1 := by omega
    have h₂ : x+2≠a := by omega
    have h₃ : evenChain a u (x+2) := by rw [even_dec]; omega
    simp [undo,h₁,h₂,h₃]
  · rw [odd_dec] at H₄
    have h₁ : x-2≠u+1 := by omega
    have h₂ : x-2≠a := by omega
    have h₃ : ¬evenChain a u (x-2) := by rw [even_dec]; omega
    have h₄ : oddChain a u (x-2) := by rw [odd_dec]; omega
    simp only [undo,if_neg h₁,if_neg h₂,if_neg h₃,if_pos h₄]
    omega
  · rw [even_dec] at H₃
    rw [odd_dec] at H₄
    have h₁ : x≠u+1 := by omega
    have h₂ : x≠a := by omega
    simp only [undo,if_neg h₁,if_neg h₂,if_neg (fun hE => H₃ ((even_dec _ _ _).mp hE)),
      if_neg (fun hO => H₄ ((odd_dec _ _ _).mp hO))]

theorem rotate_lt {a u x L : Nat} (hu : a+2≤u) (hp : u%2=a%2) (hL : u+1<L) (hx : x<L) :
    rotate a u x<L := by
  unfold rotate
  split_ifs with H₁ H₂ H₃ H₄ <;> try omega
  rw [even_dec] at H₃
  omega

theorem undo_lt {a u x L : Nat} (hu : a+2≤u) (hp : u%2=a%2) (hL : u+1<L) (hx : x<L) :
    undo a u x<L := by
  unfold undo
  split_ifs with H₁ H₂ H₃ H₄ <;> try omega
  rw [odd_dec] at H₄
  omega

/-- A cut with reversed endpoints would send x=u<a to u+1. The actual rotation has ordered endpoints. -/
theorem rotate_outside {a u x : Nat} (hx : x<a ∨ u+1<x) (hau : a≤u := by omega) : rotate a u x=x := by
  unfold rotate
  have hEven : ¬evenChain a u x := by rw [even_dec]; omega
  have hOdd : ¬oddChain a u x := by rw [odd_dec]; omega
  simp [show x≠u by omega,show x≠a+1 by omega,hEven,hOdd]

def midpoint (a u x : Nat) : Nat :=
  if evenChain a u x then x+1 else if oddChain a u x then x-1 else x

def unmidpoint (a u y : Nat) : Nat :=
  if evenChain a u y then y+1 else if oddChain a u y then y-1 else y

theorem midpoint_formula {a u x : Nat} (hx₁ : x≠u) (hx₂ : x≠a+1) :
    x+rotate a u x=2*midpoint a u x := by
  unfold rotate midpoint
  rw [if_neg hx₁,if_neg hx₂]
  split_ifs with H₁ H₂ <;> try omega
  rw [odd_dec] at H₂
  omega

theorem midpoint_range {a u x L : Nat} (hs : a+2≤u) (hp : u%2=a%2) (hu : u+1<L)
    (hx : x<L) (hx₁ : x≠u) (hx₂ : x≠a+1) :
    midpoint a u x<L ∧ midpoint a u x≠a ∧ midpoint a u x≠u+1 := by
  unfold midpoint
  split_ifs with H₁ H₂
  · rw [even_dec] at H₁
    omega
  · rw [odd_dec] at H₂
    omega
  · rw [even_dec] at H₁
    rw [odd_dec] at H₂
    omega

theorem unmidpoint_range {a u x L : Nat} (hs : a+2≤u) (hp : u%2=a%2) (hu : u+1<L)
    (hx : x<L) (hx₁ : x≠a) (hx₂ : x≠u+1) :
    unmidpoint a u x<L ∧ unmidpoint a u x≠u ∧ unmidpoint a u x≠a+1 := by
  unfold unmidpoint
  split_ifs with H₁ H₂
  · rw [even_dec] at H₁
    omega
  · rw [odd_dec] at H₂
    omega
  · rw [even_dec] at H₁
    rw [odd_dec] at H₂
    omega

theorem midpoint_inverse {a u x : Nat} (hs : a+2≤u) (hp : u%2=a%2)
    (hx₁ : x≠u) (hx₂ : x≠a+1) : unmidpoint a u (midpoint a u x)=x := by
  unfold midpoint
  split_ifs with H₁ H₂
  · rw [even_dec] at H₁
    have He : ¬evenChain a u (x+1) := by rw [even_dec]; omega
    have Ho : oddChain a u (x+1) := by rw [odd_dec]; omega
    simp only [unmidpoint,if_neg He,if_pos Ho]
    omega
  · rw [odd_dec] at H₂
    have He : evenChain a u (x-1) := by rw [even_dec]; omega
    simp only [unmidpoint,if_pos He]
    omega
  · simp only [unmidpoint,if_neg H₁,if_neg H₂]

theorem unmidpoint_inverse {a u x : Nat} (hs : a+2≤u) (hp : u%2=a%2)
    (hx₁ : x≠a) (hx₂ : x≠u+1) : midpoint a u (unmidpoint a u x)=x := by
  unfold unmidpoint
  split_ifs with H₁ H₂
  · rw [even_dec] at H₁
    have He : ¬evenChain a u (x+1) := by rw [even_dec]; omega
    have Ho : oddChain a u (x+1) := by rw [odd_dec]; omega
    simp only [midpoint,if_neg He,if_pos Ho]
    omega
  · rw [odd_dec] at H₂
    have He : evenChain a u (x-1) := by rw [even_dec]; omega
    simp only [midpoint,if_pos He]
    omega
  · simp only [midpoint,if_neg H₁,if_neg H₂]

/-- An anchor outside the rotated interval remains omitted while the
two odd crossing edges remove precisely the two stated midpoints. -/
theorem exact_midpoints {a u r L : Nat} (hs : a+2≤u) (hp : u%2=a%2) (hu : u+1<L)
    (hr : r<a ∨ u+1<r) (x : Nat) :
    (x<L ∧ x≠r ∧ x≠a ∧ x≠u+1) ↔
      ∃ y, y<L ∧ y≠r ∧ y≠u ∧ y≠a+1 ∧ midpoint a u y=x := by
  have HE : ¬evenChain a u r := by rw [even_dec]; omega
  have HO : ¬oddChain a u r := by rw [odd_dec]; omega
  have hF : midpoint a u r=r := by simp [midpoint,HE,HO]
  have hG : unmidpoint a u r=r := by simp [unmidpoint,HE,HO]
  constructor
  · rintro ⟨hL,hR,hA,hU⟩
    obtain ⟨hy,hyU,hyA⟩ := unmidpoint_range hs hp hu hL hA hU
    refine ⟨unmidpoint a u x,hy,?_,hyU,hyA,unmidpoint_inverse hs hp hA hU⟩
    intro er
    apply hR
    have H := congrArg (midpoint a u) er
    rwa [unmidpoint_inverse hs hp hA hU,hF] at H
  · rintro ⟨y,hL,hR,hU,hA,rfl⟩
    obtain ⟨hx,hxa,hxu⟩ := midpoint_range hs hp hu hL hU hA
    refine ⟨hx,?_,hxa,hxu⟩
    intro er
    apply hR
    have H := congrArg (unmidpoint a u) er
    rwa [midpoint_inverse hs hp hU hA,hG] at H

#print axioms rotate_undo
#print axioms undo_rotate
#print axioms midpoint_formula
#print axioms exact_midpoints

end DensePrime.EvenModFourRotation
