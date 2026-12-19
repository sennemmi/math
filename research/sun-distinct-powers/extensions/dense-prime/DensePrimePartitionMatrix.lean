import DensePrimeTUAbelianFiber

/-! The actual signed incidence matrix of two labeled (possibly partial)
partitions fits the totally-unimodular and finite-group fiber theorems. -/
namespace DensePrime.PartitionMatrix

open DensePrime.TwoPartitionTU DensePrime.TUAbelianFiber

variable {P Q J : Type*} [DecidableEq P] [DecidableEq Q]

/-- Each column is assigned to at most one block of each partition. -/
def incidence (p : J → Option P) (q : J → Option Q) :
    Matrix (P ⊕ Q) J ℤ
  | .inl i, j => if p j = some i then 1 else 0
  | .inr i, j => if q j = some i then -1 else 0

theorem incidence_signed (p : J → Option P) (q : J → Option Q) :
    SignedColumns (incidence p q) := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    cases i with
    | inl i =>
      by_cases h : p j = some i
      · exact Or.inr (Or.inr (by simp [incidence,h]))
      · exact Or.inr (Or.inl (by simp [incidence,h]))
    | inr i =>
      by_cases h : q j = some i
      · exact Or.inl (by simp [incidence,h])
      · exact Or.inr (Or.inl (by simp [incidence,h]))
  · intro j i k hi hk
    cases i with
    | inr i =>
      change (if q j = some i then (-1 : ℤ) else 0) = 1 at hi
      split at hi <;> omega
    | inl i =>
      cases k with
      | inr k =>
        change (if q j = some k then (-1 : ℤ) else 0) = 1 at hk
        split at hk <;> omega
      | inl k =>
        have a : p j = some i := by
          by_contra h
          simp [incidence,h] at hi
        have b : p j = some k := by
          by_contra h
          simp [incidence,h] at hk
        exact congrArg Sum.inl (Option.some.inj (a.symm.trans b))
  · intro j i k hi hk
    cases i with
    | inl i =>
      change (if p j = some i then (1 : ℤ) else 0) = -1 at hi
      split at hi <;> omega
    | inr i =>
      cases k with
      | inl k =>
        change (if p j = some k then (1 : ℤ) else 0) = -1 at hk
        split at hk <;> omega
      | inr k =>
        have a : q j = some i := by
          by_contra h
          simp [incidence,h] at hi
        have b : q j = some k := by
          by_contra h
          simp [incidence,h] at hk
        exact congrArg Sum.inr (Option.some.inj (a.symm.trans b))

theorem incidence_minor_small (p : J → Option P) (q : J → Option Q)
    {k : Nat} (r : Fin k → P ⊕ Q) (c : Fin k → J) (hr : Function.Injective r) :
    Small ((incidence p q).submatrix r c).det :=
  minor_det_small (incidence_signed p q) r c hr

/-- For selected independent block equations, put a nonzero pivot minor
first in the column indexing. Over any finite abelian group the remaining
columns bound the fiber; every block multiplier is integral. -/
theorem incidence_fiber_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {u v : Nat} (p : (Fin u ⊕ Fin v) → Option P) (q : (Fin u ⊕ Fin v) → Option Q)
    (r : Fin u → P ⊕ Q) (hr : Function.Injective r)
    (hn : ((incidence p q).submatrix r Sum.inl).det ≠ 0) (b : Fin u → G) :
    Fintype.card {x : (Fin u ⊕ Fin v) → G //
       act ((incidence p q).submatrix r id) x = b} ≤ (Fintype.card G)^v :=
  fiber_card_le _ (restrict (incidence_signed p q) r id hr) hn b

#print axioms incidence_minor_small
#print axioms incidence_fiber_le

end DensePrime.PartitionMatrix

