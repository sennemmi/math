import DensePrimeOddUnitLift
import DensePrimeTwoHolePrimeTransfer

/-! Transfer the concrete odd unit-step case back to prime-field
multiplication, keeping the degenerate projected cases separate. -/
namespace DensePrime.OddPrimeTransfer

open DensePrime.BinaryCarry DensePrime.TwoHoleTransport

theorem prime_odd_unit_two_hole {p h : Nat} [Fact p.Prime]
    (hsize : p-1=2*h) (hh : h%2=1)
    (a d : ZMod h) (u : (ZMod h)ˣ) (hu : (u:ZMod h)=d-a)
    (ha : a≠0) (hd : d≠0) (had : a+d≠0) (r0 ra c0 cb : Bool) :
    ∃ E : ZMod (2*h) ≃ (ZMod p)ˣ,
      (∀ x y, E (x+y)=E x*E y) ∧
      Matching (·*·) (E (encode h 0 r0)) (E (encode h a.val ra))
        (E (encode h 0 c0)) (E (encode h d.val cb)) := by
  letI : NeZero h := ⟨by omega⟩
  have H := DensePrime.TwoHolePrimeTransfer.prime_unit_exponents p
  rw [hsize] at H
  obtain ⟨E,hE⟩ := H
  refine ⟨E,hE,multiplicative_coordinates E hE ?_⟩
  apply residue_matching
  · exact encode_lt (by omega) _
  · exact encode_lt (ZMod.val_lt _) _
  · exact encode_lt (by omega) _
  · exact encode_lt (ZMod.val_lt _) _
  · exact DensePrime.OddUnitLift.odd_unit_two_hole hh a d u hu ha hd had r0 ra c0 cb

/-- In an odd prime projected group, unequal and non-opposite nonzero
second endpoints meet the unit-step hypothesis automatically. -/
theorem safe_prime_distinct_two_hole {p h : Nat} [Fact p.Prime] [Fact h.Prime]
    (hsize : p-1=2*h) (hh : h%2=1)
    (a d : ZMod h) (ha : a≠0) (hd : d≠0) (hda : d≠a) (had : a+d≠0)
    (r0 ra c0 cb : Bool) :
    ∃ E : ZMod (2*h) ≃ (ZMod p)ˣ,
      (∀ x y, E (x+y)=E x*E y) ∧
      Matching (·*·) (E (encode h 0 r0)) (E (encode h a.val ra))
        (E (encode h 0 c0)) (E (encode h d.val cb)) :=
  prime_odd_unit_two_hole hsize hh a d (Units.mk0 (d-a) (sub_ne_zero.mpr hda))
    rfl ha hd had r0 ra c0 cb

#print axioms prime_odd_unit_two_hole
#print axioms safe_prime_distinct_two_hole

end DensePrime.OddPrimeTransfer
