import DensePrimeProjectionNormalization
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Parity of the endpoint gap when the prime is 1 mod 8.
The square-root step uses the supplement for 2 in the pinned Mathlib.
Every subsequent parity statement is explicit reduction to ZMod 2. -/
namespace DensePrime.EndpointEvenProjection

open DensePrime.ProjectionNormalization

/-- Pull a square in the nonzero residues back to an additive double
in the cyclic exponent coordinates. -/
theorem even_exponent_of_square {p n : Nat} [Fact p.Prime]
    (E : ZMod n ≃ (ZMod p)ˣ) (hE : ∀ a b, E (a+b)=E a*E b)
    (x : ZMod n) (H : IsSquare (↑(E x) : ZMod p)) : Even x := by
  obtain ⟨z,hz⟩ := H
  have hz₀ : z≠0 := by
    intro h
    rw [h,zero_mul] at hz
    exact Units.ne_zero (E x) hz
  let v : (ZMod p)ˣ := Units.mk0 z hz₀
  let y := E.symm v
  have hy : E y=v := E.apply_symm_apply v
  have hu : E x=v*v := by
    apply Units.ext
    change (↑(E x) : ZMod p)=z*z
    exact hz
  refine ⟨y,E.injective ?_⟩
  rw [hE,hy]
  exact hu

/-- The endpoint ratio is either 2 or its inverse. Both are squares for
a prime congruent to 1 mod 8, so the row exponent is even. -/
theorem ratio_exponent_even {p n : Nat} [Fact p.Prime] (hp8 : p%8=1)
    (E : ZMod n ≃ (ZMod p)ˣ) (hE : ∀ a b, E (a+b)=E a*E b)
    (x : ZMod n) (hr : (↑(E x) : ZMod p)=2 ∨ (↑(E x) : ZMod p)=2⁻¹) :
    Even x := by
  have two : IsSquare (2 : ZMod p) :=
    (ZMod.exists_sq_eq_two_iff (p:=p) (by omega)).2 (Or.inl hp8)
  apply even_exponent_of_square E hE x
  rcases hr with h|h
  · rw [h]
    exact two
  · rw [h]
    exact two.inv

/-- An additive double in an even cyclic group has an even natural
representative, by reducing the double to ZMod 2. -/
theorem representative_even {h : Nat} (hh : 0<h) (hd : 2∣h)
    {a : ZMod h} (ha : Even a) : a.val%2=0 := by
  letI : NeZero h := ⟨by omega⟩
  obtain ⟨b,hb⟩ := ha
  have H : reduce hd a=0 := by
    rw [hb,map_add]
    have h₂ : (2 : ZMod 2)=0 := by decide
    rw [←two_mul,h₂,zero_mul]
  rw [reduce_val] at H
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ _).mp H)

/-- A common multiplier does not destroy the parity of a projected
endpoint gap, including a multiplier that is not assumed invertible. -/
theorem scaled_ratio_projection_even {p h : Nat} [Fact p.Prime]
    (hp8 : p%8=1) (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ a b, E (a+b)=E a*E b)
    (x : ZMod (2*h))
    (hr : (↑(E x) : ZMod p)=2 ∨ (↑(E x) : ZMod p)=2⁻¹)
    (u : ZMod h) : ((project h x)*u).val%2=0 := by
  obtain ⟨y,hy⟩ := ratio_exponent_even hp8 E hE x hr
  have hd : 2∣h := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  have hp2 : 2≤p := (Fact.out : p.Prime).two_le
  apply representative_even (h:=h) (by omega) hd
  refine ⟨(project h y)*u,?_⟩
  rw [hy,map_add,add_mul]

/-- The projected row gap in the endpoint-prime case is even. -/
theorem ratio_projection_even {p h : Nat} [Fact p.Prime]
    (hp8 : p%8=1) (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ a b, E (a+b)=E a*E b)
    (x : ZMod (2*h)) (hr : (↑(E x) : ZMod p)=2 ∨ (↑(E x) : ZMod p)=2⁻¹) :
    (project h x).val%2=0 := by
  simpa only [mul_one] using scaled_ratio_projection_even hp8 hsize E hE x hr 1

/-- The normalized natural gcd representative is even as well. -/
theorem gcd_ratio_projection_even {p h : Nat} [Fact p.Prime]
    (hp8 : p%8=1) (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ a b, E (a+b)=E a*E b)
    (x : ZMod (2*h)) (hr : (↑(E x) : ZMod p)=2 ∨ (↑(E x) : ZMod p)=2⁻¹) :
    ((project h x).val.gcd h)%2=0 := by
  have a : 2∣(project h x).val :=
    Nat.dvd_iff_mod_eq_zero.mpr (ratio_projection_even hp8 hsize E hE x hr)
  have b : 2∣h := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
  exact Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_gcd a b)

#print axioms even_exponent_of_square
#print axioms ratio_exponent_even
#print axioms representative_even
#print axioms scaled_ratio_projection_even
#print axioms ratio_projection_even
#print axioms gcd_ratio_projection_even

end DensePrime.EndpointEvenProjection
