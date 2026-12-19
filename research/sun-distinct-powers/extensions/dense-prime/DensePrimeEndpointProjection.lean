import DensePrimeProjectionNormalization
import DensePrimeTwoHolePrimeBranches
import Mathlib.Tactic.Ring

/-! An endpoint interval has row-gap ratio 2 or 1/2. Its projected
cyclic gap is neither zero nor antipodal in the bottom half. -/
namespace DensePrime.EndpointProjection

open DensePrime.BinaryCarry DensePrime.ProjectionNormalization

theorem twice_of_low_zero {h : Nat} (hh : 0<h) (x : ZMod (2*h))
    (hx : project h x=0) : 2*x=0 := by
  obtain ⟨b,H⟩ := encode_project hh x
  rw [hx,ZMod.val_zero] at H
  have hz : (2:ZMod (2*h))*(h:ZMod (2*h))=0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*h)
  rw [← H]
  cases b <;> simp [encode,hz]

theorem four_of_double_low_zero {h : Nat} (hh : 0<h) (x : ZMod (2*h))
    (hx : 2*project h x=0) : 4*x=0 := by
  have H : project h (2*x)=0 := by simpa only [map_mul,map_ofNat] using hx
  have ht := twice_of_low_zero hh (2*x) H
  convert ht using 1 <;> ring

/-- This is the actual obstruction used by the endpoint branch, before
separate normalizations of the two row/column holes. -/
theorem ratio_double_low_ne_zero {p h : Nat} [Fact p.Prime]
    (hp : 7≤p) (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (x : ZMod (2*h)) (hr : ((E x : (ZMod p)ˣ):ZMod p)=2 ∨ ((E x : (ZMod p)ˣ):ZMod p)=2⁻¹) :
    2*project h x≠0 := by
  intro he
  have H := four_of_double_low_zero (by omega : 0<h) x he
  have hEE : E 0=1 := by
    have hf := (hE 0 0).symm
    simp only [zero_add] at hf
    have hh : E 0 * E 0 = 1 * E 0 := by simpa only [one_mul] using hf
    exact mul_right_cancel hh
  have ha : x+x+x+x=0 := by
    rw [show x+x+x+x=4*x by ring,H]
  have hunit : (E x)^4=1 := by
    calc
      (E x)^4 = E (x+x+x+x) := by simp only [hE,pow_succ,pow_zero,one_mul]
      _ = 1 := by rw [ha,hEE]
  have hpow : (((E x : (ZMod p)ˣ):ZMod p))^4=1 := by
    have hf := congrArg (fun u : (ZMod p)ˣ => (u:ZMod p)) hunit
    simpa only [pow_succ,pow_zero,Units.val_mul,Units.val_one] using hf
  apply DensePrime.TwoHolePrimeBranches.endpoint_ratio_pow4_ne_one p hp
  rcases hr with hr | hr
  · rwa [hr] at hpow
  · rw [hr,inv_pow] at hpow
    exact inv_eq_one.mp hpow

theorem ratio_low_ne_zero_or_half {p h : Nat} [Fact p.Prime]
    (hp : 7≤p) (hsize : p-1=2*h)
    (E : ZMod (2*h) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (x : ZMod (2*h)) (hr : ((E x : (ZMod p)ˣ):ZMod p)=2 ∨ ((E x : (ZMod p)ˣ):ZMod p)=2⁻¹) :
    project h x≠0 ∧ (h%2=0 → project h x≠((h/2:Nat):ZMod h)) := by
  have hu := ratio_double_low_ne_zero hp hsize E hE x hr
  constructor
  · intro hz
    exact hu (by simp [hz])
  · intro hEven hz
    apply hu
    rw [hz]
    have he : 2*(h/2)=h := by omega
    have hf := congrArg (fun n : Nat => (n:ZMod h)) he
    simpa only [Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using hf

#print axioms twice_of_low_zero
#print axioms four_of_double_low_zero
#print axioms ratio_double_low_ne_zero
#print axioms ratio_low_ne_zero_or_half

end DensePrime.EndpointProjection
