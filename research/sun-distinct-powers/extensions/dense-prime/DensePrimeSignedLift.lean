import DensePrimeQuadraticEnvelope
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! Exact algebra for the signed-lift argument: two collisions eliminate
the shift, the normalized labels are small, and the multiplier cannot
vanish modulo a prime divisor above the width.  The subsequent signed
real matching and collision-cycle argument are separate. -/

namespace DensePrime.SignedLift

private theorem cancel_unit {R : Type*} [CommRing R] (u : Rˣ) {a b : R}
    (h : a*(u:R)=b*(u:R)) : a=b := by
  have hu : (u:R)*(↑u⁻¹:R)=1 := by simp
  have hh := congrArg (fun z : R => z * (↑u⁻¹:R)) h
  simpa only [mul_assoc,hu,mul_one] using hh

/-- The affine relation follows from the two collisions over any
commutative ring, without division by elements which might be zero divisors. -/
theorem collision_shift {R : Type*} [CommRing R] (r i j s t : R) (x : Rˣ) (y : R)
    (h₁ : (r+i)*(x:R)=(r+j)*y) (h₂ : (r+s)*(x:R)=(r+t)*y) :
    ((s-i)-(t-j))*r = (t-j)*i - (s-i)*j := by
  have hcross : (r+i)*(r+t)=(r+j)*(r+s) := by
    apply cancel_unit x
    calc
      (r+i)*(r+t)*(x:R) = ((r+i)*(x:R))*(r+t) := by ring
      _ = (r+j)*y*(r+t) := by rw [h₁]
      _ = (r+j)*((r+t)*y) := by ring
      _ = (r+j)*((r+s)*(x:R)) := by rw [h₂]
      _ = (r+j)*(r+s)*(x:R) := by ring
  linear_combination -hcross

def multiplier (i j s t : ℤ) : ℤ := (s-i)-(t-j)
def label (i j s t h : ℤ) : ℤ := multiplier i j s t*h+(t-j)*i-(s-i)*j

/-- After normalization the labels are determinants of three points in
a square of side length k−1. -/
theorem label_bound {i j s t h k : ℤ} (hk : 1 ≤ k)
    (hi₀ : 1 ≤ i) (hi₁ : i ≤ k) (hj₀ : 1 ≤ j) (hj₁ : j ≤ k)
    (hs₀ : 1 ≤ s) (hs₁ : s ≤ k) (ht₀ : 1 ≤ t) (ht₁ : t ≤ k)
    (hh₀ : 1 ≤ h) (hh₁ : h ≤ k) : |label i j s t h| ≤ (k-1)*(k-1) := by
  have ha : DensePrime.QuadraticEnvelope.box (k-1) (i-1,j-1) := ⟨by omega,by omega,by omega,by omega⟩
  have hb : DensePrime.QuadraticEnvelope.box (k-1) (s-1,t-1) := ⟨by omega,by omega,by omega,by omega⟩
  have hc : DensePrime.QuadraticEnvelope.box (k-1) (h-1,h-1) := ⟨by omega,by omega,by omega,by omega⟩
  have he : label i j s t h =
      DensePrime.QuadraticEnvelope.triangle (i-1,j-1) (s-1,t-1) (h-1,h-1) := by
    unfold label multiplier DensePrime.QuadraticEnvelope.triangle
    dsimp
    ring
  rw [he]
  exact DensePrime.QuadraticEnvelope.triangle_bound (by omega) ha hb hc

theorem normalized_label_mod {n : ℕ} (r i j s t : ℤ) (x : (ZMod n)ˣ) (y : ZMod n)
    (h₁ : ((r:ZMod n)+i)*(x:ZMod n)=((r:ZMod n)+j)*y)
    (h₂ : ((r:ZMod n)+s)*(x:ZMod n)=((r:ZMod n)+t)*y) (h : ℤ) :
    (label i j s t h : ZMod n) =
      (multiplier i j s t : ZMod n)*((r:ZMod n)+h) := by
  have he := collision_shift (r:ZMod n) (i:ZMod n) (j:ZMod n) (s:ZMod n) (t:ZMod n)
    x y h₁ h₂
  simp only [label,multiplier,Int.cast_add,Int.cast_mul,Int.cast_sub]
  linear_combination -he

private theorem short_nonzero_mod {p : ℕ} {z : ℤ} (hz : z≠0) (hp : z.natAbs<p) :
    (z:ZMod p)≠0 := by
  intro hh
  have ha := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh) hz
  rw [Int.natAbs_natCast] at ha
  omega

/-- No prime divisor above the two small nonzero differences can kill
the normalization multiplier. The inputs are the two collision rows
and columns and their induced shift equation. -/
theorem multiplier_mod_prime_ne_zero {p n : ℕ} [Fact p.Prime] (hpn : p∣n)
    (r i j s t : ℤ) (hij : i≠j) (htj : t≠j)
    (hsmall₁ : (i-j).natAbs<p) (hsmall₂ : (t-j).natAbs<p)
    (he : (multiplier i j s t : ZMod n)*(r:ZMod n) =
      ((t-j)*i-(s-i)*j : ℤ)) :
    (multiplier i j s t : ZMod p)≠0 := by
  have hp := congrArg (ZMod.castHom hpn (ZMod p)) he
  simp only [map_mul,map_intCast] at hp
  intro hz
  rw [hz,zero_mul] at hp
  have hprod : ((t-j : ℤ):ZMod p)*((i-j : ℤ):ZMod p)=0 := by
    simp only [multiplier,Int.cast_sub,Int.cast_mul] at hp hz ⊢
    linear_combination -hp + (j:ZMod p)*hz
  exact (mul_ne_zero (short_nonzero_mod (sub_ne_zero.mpr htj) hsmall₂)
    (short_nonzero_mod (sub_ne_zero.mpr hij) hsmall₁)) hprod

#print axioms collision_shift
#print axioms label_bound
#print axioms normalized_label_mod
#print axioms multiplier_mod_prime_ne_zero

end DensePrime.SignedLift
