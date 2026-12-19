import PermanentEightCertificates

namespace SunPower.ScaledValuation
open scoped BigOperators

/-- A common additive shift in the powers merely scales the permanent. -/
theorem powerPermanent_shift_eightLocal {R : Type*} [CommRing R] {n : ℕ}
    (w : Fin n → R) (e : Fin n → ℕ) (k : ℕ) :
    powerPermanent w (fun i => k + e i) =
    (∏ i, w i ^ k) * powerPermanent w e := by
  classical
  unfold powerPermanent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [pow_add, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun i => w i ^ k)]

/-- Transport the checked shifted integer permanent into the cyclic
prime-power matching criterion without dividing inside ZMod. -/
theorem prime_power_of_shifted_permanent {p k n t c : ℕ} [Fact p.Prime]
    (w : Fin n → ℕ) (x : Fin n → ZMod (p^(k+1))) (hx : Function.Injective x)
    (ht : (t : ZMod p) ≠ 0) (htp : (p-1).Coprime t)
    (hc : powerPermanent (fun i => (w i : ZMod p)) (fun i => c+t*i.val) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n),
      Function.Injective (fun i => (w i : ZMod (p^(k+1))) * x (σ i)) := by
  refine prime_power_weights_scaled w x hx ht htp ?_
  intro hz
  rw [powerPermanent_shift_eightLocal, hz, mul_zero] at hc
  exact hc rfl

#print axioms powerPermanent_shift_eightLocal
#print axioms prime_power_of_shifted_permanent
end SunPower.ScaledValuation
