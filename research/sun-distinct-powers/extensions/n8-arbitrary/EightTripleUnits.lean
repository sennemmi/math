import EightLocalCore

namespace SunDistinctPowers.EightLocal

/-- Distinct directed weight quotients imply uniqueness of a collision's
two rows. Units are essential for cancellation in composite modulus. -/
theorem triple_units_of_unique_ratios {R : Type*} [CommRing R]
    (w x : Fin 3 → Rˣ)
    (hquot : ∀ {i j k l : Fin 3}, i ≠ j → k ≠ l →
      w j / w i = w l / w k → i = k ∧ j = l) :
    ∃ s : Equiv.Perm (Fin 3),
      Function.Injective (fun i => ((w i : Rˣ) : R) * ((x (s i) : Rˣ) : R)) := by
  apply triple_collision_count (fun i j => (w i : R) * (x j : R))
  intro a b i j k l _ hij hkl h₁ h₂
  apply hquot hij hkl
  have e₁ : w i * x a = w j * x b := Units.val_injective h₁
  have e₂ : w k * x a = w l * x b := Units.val_injective h₂
  have e₁' : x a / x b = w j / w i := by
    apply (div_eq_div_iff_mul_eq_mul).2
    simpa only [mul_comm] using e₁
  have e₂' : x a / x b = w l / w k := by
    apply (div_eq_div_iff_mul_eq_mul).2
    simpa only [mul_comm] using e₂
  exact e₁'.symm.trans e₂'

#print axioms triple_units_of_unique_ratios
end SunDistinctPowers.EightLocal
