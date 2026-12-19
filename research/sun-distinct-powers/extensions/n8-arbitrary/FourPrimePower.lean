import EightPrimeTransfer
import ScaledPrimePowerEight
namespace SunPower.ScaledValuation
private theorem integerEval_to_mod_nonzero {p n v : ℕ} (w : Fin n → ℕ) (e : Fin n → ℕ)
    (he : powerPermanent (fun i => ((w i : ℕ) : ℤ)) e = (v : ℤ))
    (hv : ¬ p ∣ v) : powerPermanent (fun i => (w i : ZMod p)) e ≠ 0 := by
  have hh := map_powerPermanent (Int.castRingHom (ZMod p)) (fun i => (w i : ℤ)) e
  rw [he] at hh
  change (((v : ℤ) : ZMod p)) = powerPermanent (fun i => (((w i : ℕ) : ℤ) : ZMod p)) e at hh
  simp only [Int.cast_natCast] at hh
  rw [← hh]
  exact fun h => hv ((ZMod.natCast_eq_zero_iff v p).mp h)

private theorem qlow1 : powerPermanent (fun i : Fin 4 => ((1+i.val : ℕ) : ℤ)) (fun i => 4+1*i.val) = 2043740160 := by
  have hw : (fun i : Fin 4 => ((1+i.val : ℕ) : ℤ)) = ![1,2,3,4] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_1_15
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem qlow3 : powerPermanent (fun i : Fin 4 => ((1+i.val : ℕ) : ℤ)) (fun i => 12+3*i.val) = 112883885561614566508462080 := by
  have hw : (fun i : Fin 4 => ((1+i.val : ℕ) : ℤ)) = ![1,2,3,4] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_3_15
  congr 1 <;> (funext i; fin_cases i <;> decide)

theorem four_low_prime_power {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 4 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 4),
      Function.Injective (fun i => ((1+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have useW (t c v : ℕ) (he : powerPermanent (fun i : Fin 4 => ((1+i.val : ℕ) : ℤ))
      (fun i => c+t*i.val) = (v : ℤ)) (h : ¬ p ∣ v)
      (ht : ¬ p ∣ t) (hc : (p-1).Coprime t) :=
    prime_power_of_shifted_permanent (fun i => 1+i.val) x hx
      (fun hz => ht ((ZMod.natCast_eq_zero_iff t p).mp hz)) hc
      (integerEval_to_mod_nonzero _ _ he h)
  by_cases hz : p ∣ 2043740160
  · have hf : (2043740160 : ℕ) = 2^16 * (3^4 * (5 * (7 * 11))) := by norm_num
    rw [hf] at hz
    simp only [hp.dvd_mul] at hz
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases hz with h | h | h | h | h
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp Nat.prime_three (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) h; omega
    · have := eqp (by norm_num : Nat.Prime 7) h; omega
    · obtain rfl := eqp (by norm_num : Nat.Prime 11) h
      exact useW 3 12 _ qlow3 (by decide) (by decide) (by decide)
  · exact useW 1 4 _ qlow1 hz (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (Nat.coprime_one_right _)
#print axioms four_low_prime_power

private theorem qhigh1 : powerPermanent (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) (fun i => 4+1*i.val) = 14556388424417280000 := by
  have hw : (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) = ![5,6,7,8] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_1_240
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem qhigh5 : powerPermanent (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) (fun i => 20+5*i.val) = 7802593896399955354596033359529029078821058009550427676552894228516044800000000000000000000 := by
  have hw : (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) = ![5,6,7,8] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_5_240
  congr 1 <;> (funext i; fin_cases i <;> decide)

private theorem qhigh3 : powerPermanent (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) (fun i => 12+3*i.val) = 8800944927250777974342923070318153132146688000000000000 := by
  have hw : (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ)) = ![5,6,7,8] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_3_240
  congr 1 <;> (funext i; fin_cases i <;> decide)

theorem four_high_prime_power {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 4 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 4),
      Function.Injective (fun i => ((5+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have useW (t c v : ℕ) (he : powerPermanent (fun i : Fin 4 => ((5+i.val : ℕ) : ℤ))
      (fun i => c+t*i.val) = (v : ℤ)) (h : ¬ p ∣ v)
      (ht : ¬ p ∣ t) (hc : (p-1).Coprime t) :=
    prime_power_of_shifted_permanent (fun i => 5+i.val) x hx
      (fun hz => ht ((ZMod.natCast_eq_zero_iff t p).mp hz)) hc
      (integerEval_to_mod_nonzero _ _ he h)
  by_cases hz : p ∣ 14556388424417280000
  · have hf : (14556388424417280000 : ℕ) = 2^25 * (3^4 * (5^4 * (7^4 * (43 * 83)))) := by norm_num
    rw [hf] at hz
    simp only [hp.dvd_mul] at hz
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases hz with h | h | h | h | h | h
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp Nat.prime_three (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 7) (hp.dvd_of_dvd_pow h); omega
    · obtain rfl := eqp (by norm_num : Nat.Prime 43) h
      exact useW 5 20 _ qhigh5 (by decide) (by decide) (by decide)
    · obtain rfl := eqp (by norm_num : Nat.Prime 83) h
      exact useW 3 12 _ qhigh3 (by decide) (by decide) (by decide)
  · exact useW 1 4 _ qhigh1 hz (fun h => by have := Nat.le_of_dvd (by decide) h; omega)
      (Nat.coprime_one_right _)
#print axioms four_high_prime_power
end SunPower.ScaledValuation