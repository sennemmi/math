import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! The two colour gaps which force either a free colour or a crossing
edge in any odd-base two-segment lift. These equalities do not presume
a unit step, so the three-block weighted cycle can also use them. -/
open scoped BigOperators
namespace DensePrime.TwoCutSums

theorem left_colour_gap {R : Type*} [CommRing R] (V : Nat → R) (z : R) (c : Nat) :
    (∑ i ∈ Finset.range c, (V i+z*V (i+1))) -
      (∑ i ∈ Finset.range c, (1+z)*V i) = z*(V c-V 0) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linear_combination ih

theorem right_colour_gap {R : Type*} [CommRing R] (V : Nat → R) (z : R) (c n : Nat) :
    (∑ i ∈ Finset.range n, (V (c+i)+z*V (c+i+1))) -
      (∑ i ∈ Finset.range n, (1+z)*V (c+i+1)) = V c-V (c+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linear_combination ih

/-- Distinct colours on each side and different total sums prevent every
colour appearing on both sides. Applied to one cut segment, a colour
unmatched within it is either globally free or crosses the cut. -/
theorem colour_without_local_partner {α β R : Type*} [AddCommMonoid R] [DecidableEq R]
    (A : Finset α) (B : Finset β) (f : α → R) (g : β → R)
    (hf : Set.InjOn f A) (hg : Set.InjOn g B)
    (hne : (∑ a ∈ A, f a) ≠ ∑ b ∈ B, g b) :
    (∃ a ∈ A, ∀ b ∈ B, f a ≠ g b) ∨ (∃ b ∈ B, ∀ a ∈ A, f a ≠ g b) := by
  classical
  by_contra! hn
  have h : A.image f=B.image g := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨b,hb,he⟩ := hn.1 a ha
      exact ⟨b,hb,he.symm⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨a,ha,he⟩ := hn.2 b hb
      exact ⟨a,ha,he⟩
  apply hne
  calc
    _ = ∑ x ∈ A.image f, x := (Finset.sum_image (fun a ha b hb he => hf ha hb he)).symm
    _ = ∑ x ∈ B.image g, x := by rw [h]
    _ = _ := Finset.sum_image (fun a ha b hb he => hg ha hb he)

#print axioms left_colour_gap
#print axioms right_colour_gap
#print axioms colour_without_local_partner

end DensePrime.TwoCutSums
