import EightPrimeTransfer
import ScaledPrimePowerEight

namespace SunPower.ScaledValuation
open scoped BigOperators

private theorem integerEval_to_mod_nonzero {p n v : ℕ}
    (e : Fin n → ℕ)
    (he : powerPermanent (fun i : Fin n => ((i.val+1 : ℕ) : ℤ)) e = (v : ℤ))
    (hv : ¬ p ∣ v) :
    powerPermanent (fun i : Fin n => ((i.val+1 : ℕ) : ZMod p)) e ≠ 0 := by
  have hh := map_powerPermanent (Int.castRingHom (ZMod p))
    (fun i : Fin n => ((i.val+1 : ℕ) : ℤ)) e
  rw [he] at hh
  change (((v : ℤ) : ZMod p)) =
    powerPermanent (fun i : Fin n => (((i.val+1 : ℕ) : ℤ) : ZMod p)) e at hh
  simp only [Int.cast_natCast] at hh
  rw [← hh]
  exact fun h => hv ((ZMod.natCast_eq_zero_iff v p).mp h)

private theorem six_weights :
    (fun i : Fin 6 => ((i.val+1 : ℕ) : ℤ)) = ![1,2,3,4,5,6] := by
  funext i
  fin_cases i <;> decide

private theorem six_v1 :
    powerPermanent (fun i : Fin 6 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 2+1*i.val) = 82776219118387200 := by
  rw [six_weights]
  refine Eq.trans ?_ val_1_63
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem six_v3 :
    powerPermanent (fun i : Fin 6 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 6+3*i.val) = 122659027400672108895533760345941666168832000000 := by
  rw [six_weights]
  refine Eq.trans ?_ val_3_63
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem six_v5 :
    powerPermanent (fun i : Fin 6 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 10+5*i.val) = 529074274309761294893130355484743292180618441919383168464933795921920000000000 := by
  rw [six_weights]
  refine Eq.trans ?_ val_5_63
  congr 1 <;> (funext i; fin_cases i <;> decide)

theorem six_prime_power_local {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 6 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6),
      Function.Injective (fun i => ((i.val+1 : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have applyWitness (t c v : ℕ)
      (he : powerPermanent (fun i : Fin 6 => ((i.val+1 : ℕ) : ℤ))
        (fun i => c+t*i.val) = (v : ℤ)) (h : ¬ p ∣ v)
      (ht : ¬ p ∣ t) (hc : (p-1).Coprime t) :=
    prime_power_of_shifted_permanent (fun i => i.val+1) x hx
      (fun hz => ht ((ZMod.natCast_eq_zero_iff t p).mp hz)) hc
      (integerEval_to_mod_nonzero _ he h)
  by_cases hz : p ∣ 82776219118387200
  · have hf : (82776219118387200 : ℕ) =
        2^14 * (3^6 * (5^2 * (7^2 * (41 * (43 * 3209))))) := by norm_num
    rw [hf] at hz
    simp only [hp.dvd_mul] at hz
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases hz with h | h | h | h | h | h | h
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp Nat.prime_three (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 7) (hp.dvd_of_dvd_pow h); omega
    · obtain rfl := eqp (by norm_num : Nat.Prime 41) h
      exact applyWitness 3 6 _ six_v3 (by decide) (by decide) (by decide)
    · obtain rfl := eqp (by norm_num : Nat.Prime 43) h
      exact applyWitness 5 10 _ six_v5 (by decide) (by decide) (by decide)
    · obtain rfl := eqp (by norm_num : Nat.Prime 3209) h
      exact applyWitness 3 6 _ six_v3 (by decide) (by decide) (by decide)
  · exact applyWitness 1 2 _ six_v1 hz (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (Nat.coprime_one_right _)

#print axioms six_prime_power_local
end SunPower.ScaledValuation