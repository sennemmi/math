import DensePrimeEffectiveNearFull

/- External client of the audited API. State all mathematical predicates explicitly. -/
open scoped BigOperators
namespace IndependentCheck
variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem missingSet (A B : Finset G) (t : ℕ) (ht : 0 < t)
    (size : (2 : ℕ)^1000 ≤ Fintype.card G)
    (range : (t : ℝ) ≤ (Fintype.card G : ℝ)^((5767659 : ℝ)/10000000))
    (a : A.card + t = Fintype.card G) (b : B.card + t = Fintype.card G) :
    (∃ e : A ≃ B, Function.Injective (fun x : A => (x : G) + (e x : G))) ↔
    ∃ Z : Finset G, Z.card = t ∧
      (∑ z ∈ Z, z) = (∑ x : G, x) - (∑ x ∈ A, x) - ∑ x ∈ B, x := by
  have h : (t : ℝ) ≤ (Fintype.card G : ℝ)^((1 : ℝ)/2+0.0767659) := by
    rw [show (1 : ℝ)/2+0.0767659 = (5767659 : ℝ)/10000000 by norm_num]
    exact range
  exact DensePrime.nearFull_abelian_effective A B ht size h (by omega) (by omega)

theorem exception (A B : Finset G) (t : ℕ) (ht : 0 < t)
    (size : (2 : ℕ)^1000 ≤ Fintype.card G)
    (range : (t : ℝ) ≤ (Fintype.card G : ℝ)^((5767659 : ℝ)/10000000))
    (a : A.card + t = Fintype.card G) (b : B.card + t = Fintype.card G) :
    (∃ e : A ≃ B, Function.Injective (fun x : A => (x : G) + (e x : G))) ↔
    ¬ ((∀ x : G, x + x = 0) ∧ t = 2 ∧
      (∑ x : G, x) - (∑ x ∈ A, x) - (∑ x ∈ B, x) = 0) := by
  have h : (t : ℝ) ≤ (Fintype.card G : ℝ)^((1 : ℝ)/2+0.0767659) := by
    rw [show (1 : ℝ)/2+0.0767659 = (5767659 : ℝ)/10000000 by norm_num]
    exact range
  exact DensePrime.nearFull_abelian_effective_iff_not_exception A B ht size h
    (by omega) (by omega)

#print axioms missingSet
#print axioms exception
#check @missingSet
#check @exception
end IndependentCheck
