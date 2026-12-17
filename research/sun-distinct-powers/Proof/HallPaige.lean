import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card

/-! The external input from Müyesser–Pokrovskiy, Invent. Math.,
Theorem 1.4 (DOI 10.1007/s00222-025-01328-x).
The entire result is a proposition, not a declaration of an axiom. -/

universe u

namespace SunDistinctPowers

/-- Translation of a set by a group element. -/
def translate {G : Type u} [AddCommGroup G] (g : G) (A : Set G) : Set G :=
  (fun x => g + x) '' A

/-- A transversal of the subsquare with rows indexed by A and columns by B. -/
def HasTransversal {G : Type u} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∃ e : (↥A) ≃ (↥B), Function.Injective (fun x : ↥A => x.val + (e x).val)

/-- The first published exception: two translates of a single subgroup
whose 2-primary part is nontrivial cyclic. -/
def MPCosetException {G : Type u} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (g₁ g₂ : G) (H : AddSubgroup G)
    (O : Type u) (inst : AddCommGroup O) (fintypeO : Fintype O),
    letI := inst
    letI := fintypeO
    Odd (Fintype.card O) ∧
    Nonempty (H ≃+ (ZMod (2*k) × O)) ∧
    translate g₁ (A : Set G) = (H : Set G) ∧
    translate g₂ (B : Set G) = (H : Set G)

/-- The second published exception: two translates of the same elementary
abelian 2-group with two distinct omissions apiece, subject to the sum condition. -/
def MPTwoOmissionsException {G : Type u} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∃ (k : ℕ) (_ : 1 ≤ k) (g₁ g₂ : G) (H : AddSubgroup G)
    (a₁ a₂ b₁ b₂ : H),
    Nonempty (H ≃+ (Fin k → ZMod 2)) ∧
    a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ a₁ + a₂ + b₁ + b₂ = 0 ∧
    translate g₁ (A : Set G) = (H : Set G) \ ({a₁.val, a₂.val} : Set G) ∧
    translate g₂ (B : Set G) = (H : Set G) \ ({b₁.val, b₂.val} : Set G)

/-- Theorem 1.4 in additive notation; the eventual threshold is uniform in G. -/
def MuyesserPokrovskiyThm14 : Prop :=
  ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n →
    ∀ (G : Type u) [AddCommGroup G] (A B : Finset G),
      A.card = n → B.card = n →
      HasTransversal A B ∨ MPCosetException A B ∨ MPTwoOmissionsException A B

#print axioms MuyesserPokrovskiyThm14

end SunDistinctPowers
