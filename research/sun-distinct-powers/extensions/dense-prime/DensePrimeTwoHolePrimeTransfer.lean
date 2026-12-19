import DensePrimeTwoHoleTransport
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralDomain

/-! Connect the explicit cyclic constructions with the multiplication
table of the nonzero residues of a prime field. -/

namespace DensePrime.TwoHolePrimeTransfer

open DensePrime.TwoHoleTransport DensePrime.BinaryCarry

private def multiplicativeTag (A : Type*) : A ≃ Multiplicative A where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cyclic additive exponent labels of the multiplicative units. -/
theorem prime_unit_exponents (p : Nat) [Fact p.Prime] :
    ∃ E : ZMod (p-1) ≃ (ZMod p)ˣ, ∀ x y, E (x+y)=E x*E y := by
  let G := (ZMod p)ˣ
  have hG : IsCyclic G := inferInstance
  let E := zmodCyclicMulEquiv hG
  have hcard : Nat.card G=p-1 := by
    rw [Nat.card_eq_fintype_card]
    exact ZMod.card_units p
  have h : ∃ f : ZMod (Nat.card G) ≃ G, ∀ x y, f (x+y)=f x*f y := by
    refine ⟨(multiplicativeTag _).trans E.toEquiv, ?_⟩
    intro x y
    change E (Multiplicative.ofAdd (x+y)) =
      E (Multiplicative.ofAdd x)*E (Multiplicative.ofAdd y)
    exact E.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)
  rwa [hcard] at h

/-- The entire normalized mixed-parity branch in the multiplicative prime
field. The four high bits are arbitrary. This does not assume the
remaining columns are an interval. -/
theorem prime_mixed_parity {p m a b : Nat} [Fact p.Prime] (hsize : p-1=2*(2*m))
    (hm : 2≤m) (ha₀ : 0<a) (ha : a<m) (hb : b<m)
    (r₀ ra c₀ cb : Bool) :
    ∃ E : ZMod (2*(2*m)) ≃ (ZMod p)ˣ,
      (∀ x y, E (x+y)=E x*E y) ∧
      Matching (·*·) (E (encode (2*m) 0 r₀)) (E (encode (2*m) (2*a) ra))
        (E (encode (2*m) 0 c₀)) (E (encode (2*m) (2*b+1) cb)) := by
  have h := prime_unit_exponents p
  rw [hsize] at h
  obtain ⟨E,hE⟩ := h
  exact ⟨E,hE,multiplicative_coordinates E hE (mixed_residue hm ha₀ ha hb _ _ _ _)⟩

#print axioms prime_unit_exponents
#print axioms prime_mixed_parity

end DensePrime.TwoHolePrimeTransfer
