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

private theorem five_weights :
    (fun i : Fin 5 => ((i.val+1 : ℕ) : ℤ)) = ![1,2,3,4,5] := by
  funext i
  fin_cases i <;> decide

private theorem five_v1 :
    powerPermanent (fun i : Fin 5 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 3+i.val) = 14735589120000 := by
  rw [five_weights]
  refine Eq.trans ?_ val_1_31
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem five_v3 :
    powerPermanent (fun i : Fin 5 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 9+3*i.val) = 5928560139273366165352611840000000000 := by
  rw [five_weights]
  refine Eq.trans ?_ val_3_31
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem five_v5 :
    powerPermanent (fun i : Fin 5 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 15+5*i.val) =
      5530533123949094559350184490343032730261913600000000000000000 := by
  rw [five_weights]
  refine Eq.trans ?_ val_5_31
  congr 1 <;> (funext i; fin_cases i <;> decide)

theorem five_prime_power_local {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 5 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 5),
      Function.Injective (fun i => ((i.val+1 : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have applyWitness (t c v : ℕ)
      (he : powerPermanent (fun i : Fin 5 => ((i.val+1 : ℕ) : ℤ))
        (fun i => c+t*i.val) = (v : ℤ)) (h : ¬ p ∣ v)
      (ht : ¬ p ∣ t) (hc : (p-1).Coprime t) :=
    prime_power_of_shifted_permanent (fun i => i.val+1) x hx
      (fun hz => ht ((ZMod.natCast_eq_zero_iff t p).mp hz)) hc
      (integerEval_to_mod_nonzero _ he h)
  by_cases hz : p ∣ 14735589120000
  · have hf : (14735589120000 : ℕ) = 120^3 * (2^2 * (5 * (7 * (17 * 3583)))) := by
      norm_num
    rw [hf] at hz
    simp only [hp.dvd_mul] at hz
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases hz with h | h | h | h | h | h
    · have hn := hp.dvd_of_dvd_pow h
      rw [show (120 : ℕ) = 2^3 * (3*5) by norm_num] at hn
      simp only [hp.dvd_mul] at hn
      rcases hn with k | k | k
      · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow k); omega
      · have := eqp Nat.prime_three k; omega
      · have := eqp (by norm_num : Nat.Prime 5) k; omega
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) h; omega
    · have := eqp (by norm_num : Nat.Prime 7) h; omega
    · obtain rfl := eqp (by norm_num : Nat.Prime 17) h
      exact applyWitness 3 9 _ five_v3 (by decide) (by decide) (by decide)
    · obtain rfl := eqp (by norm_num : Nat.Prime 3583) h
      exact applyWitness 5 15 _ five_v5 (by decide) (by decide) (by decide)
  · exact applyWitness 1 3 _ five_v1 hz (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (Nat.coprime_one_right _)

#print axioms five_prime_power_local
end SunPower.ScaledValuation
