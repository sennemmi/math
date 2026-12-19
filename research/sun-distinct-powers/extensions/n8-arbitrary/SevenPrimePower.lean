import SevenPratt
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

private theorem seven_weights :
    (fun i : Fin 7 => ((i.val+1 : ℕ) : ℤ)) = ![1,2,3,4,5,6,7] := by
  funext i
  fin_cases i <;> decide

private theorem seven_v1 :
    powerPermanent (fun i : Fin 7 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 1+1*i.val) = 244880865408774389760 := by
  rw [seven_weights]
  refine Eq.trans ?_ val_1_127
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem seven_v3 :
    powerPermanent (fun i : Fin 7 => ((i.val+1 : ℕ) : ℤ))
      (fun i => 3+3*i.val) = 317406479413138008628641263758364554011763569252630528000 := by
  rw [seven_weights]
  refine Eq.trans ?_ val_3_127
  congr 1 <;> (funext i; fin_cases i <;> decide)

theorem seven_prime_power_local {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 7 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 7),
      Function.Injective (fun i => ((i.val+1 : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have applyWitness (t c v : ℕ)
      (he : powerPermanent (fun i : Fin 7 => ((i.val+1 : ℕ) : ℤ))
        (fun i => c+t*i.val) = (v : ℤ)) (h : ¬ p ∣ v)
      (ht : ¬ p ∣ t) (hc : (p-1).Coprime t) :=
    prime_power_of_shifted_permanent (fun i => i.val+1) x hx
      (fun hz => ht ((ZMod.natCast_eq_zero_iff t p).mp hz)) hc
      (integerEval_to_mod_nonzero _ he h)
  by_cases hz : p ∣ 244880865408774389760
  · have hf : (244880865408774389760 : ℕ) =
        2^14 * (3^6 * (5 * (7^3 * 11954825999))) := by norm_num
    rw [hf] at hz
    simp only [hp.dvd_mul] at hz
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases hz with h | h | h | h | h
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp Nat.prime_three (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) h; omega
    · have := eqp (by norm_num : Nat.Prime 7) (hp.dvd_of_dvd_pow h); omega
    · obtain rfl := eqp SunDistinctPowers.EightLocal.prime_seven_exception h
      exact applyWitness 3 3 _ seven_v3 (by decide) (by decide) (by decide)
  · exact applyWitness 1 1 _ seven_v1 hz (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (Nat.coprime_one_right _)

#print axioms seven_prime_power_local
end SunPower.ScaledValuation