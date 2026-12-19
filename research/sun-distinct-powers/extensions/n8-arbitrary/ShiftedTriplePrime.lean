import EightPrimeTransfer
import ScaledPrimePowerEight

namespace SunPower.ScaledValuation

private theorem shiftedTriplePrime {p k : ℕ} [Fact p.Prime] {r v : ℕ}
    (hp9 : 9 < p) (hf : ∃ a b c d : ℕ, v = 2^a * (3^b * (5^c * 7^d)))
    (hv : powerPermanent (fun i : Fin 3 => ((r+i.val : ℕ) : ℤ))
      (fun i => 5+i.val) = (v : ℤ))
    (x : Fin 3 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i => ((r+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ v := by
    obtain ⟨a,b,c,d,hv⟩ := hf
    rw [hv]
    simp only [hp.dvd_mul]
    intro h
    have eqp {q : ℕ} (hq : q.Prime) (hh : p∣q) :=
      (Nat.dvd_prime_two_le hq hp.two_le).mp hh
    rcases h with h|h|h|h
    · have := eqp Nat.prime_two (hp.dvd_of_dvd_pow h); omega
    · have := eqp Nat.prime_three (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 5) (hp.dvd_of_dvd_pow h); omega
    · have := eqp (by norm_num : Nat.Prime 7) (hp.dvd_of_dvd_pow h); omega
  have ht : ((1 : ℕ) : ZMod p) ≠ 0 := by
    simpa only [Nat.cast_one] using (one_ne_zero : (1 : ZMod p) ≠ 0)
  refine prime_power_of_shifted_permanent (t := 1) (c := 5)
    (fun i => r+i.val) x hx ht (Nat.coprime_one_right _) ?_
  have hh := map_powerPermanent (Int.castRingHom (ZMod p))
    (fun i : Fin 3 => ((r+i.val : ℕ) : ℤ)) (fun i => 5+i.val)
  rw [hv] at hh
  change (((v : ℤ) : ZMod p)) =
    powerPermanent (fun i : Fin 3 => (((r+i.val : ℕ) : ℤ) : ZMod p)) (fun i => 5+i.val) at hh
  simp only [Int.cast_natCast] at hh
  simp only [one_mul]
  rw [← hh]
  exact fun h => hnd ((ZMod.natCast_eq_zero_iff v p).mp h)

theorem triple_456_prime_power {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 3 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i => ((4+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  refine shiftedTriplePrime (v := 18662400000000) hp9 ⟨16,6,8,0,by norm_num⟩ ?_ x hx
  have hw : (fun i : Fin 3 => ((4+i.val : ℕ) : ℤ)) = ![4,5,6] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_1_56
  congr 1 <;> (funext i; fin_cases i <;> decide)
#print axioms triple_456_prime_power

theorem triple_567_prime_power {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 3 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i => ((5+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  refine shiftedTriplePrime (v := 529299489600000) hp9 ⟨9,9,5,5,by norm_num⟩ ?_ x hx
  have hw : (fun i : Fin 3 => ((5+i.val : ℕ) : ℤ)) = ![5,6,7] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_1_112
  congr 1 <;> (funext i; fin_cases i <;> decide)
#print axioms triple_567_prime_power

theorem triple_678_prime_power {p k : ℕ} [Fact p.Prime] (hp9 : 9 < p)
    (x : Fin 3 → ZMod (p^(k+1))) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 3),
      Function.Injective (fun i => ((6+i.val : ℕ) : ZMod (p^(k+1))) * x (σ i)) := by
  refine shiftedTriplePrime (v := 8813365017182208) hp9 ⟨21,6,0,8,by norm_num⟩ ?_ x hx
  have hw : (fun i : Fin 3 => ((6+i.val : ℕ) : ℤ)) = ![6,7,8] := by
    funext i
    fin_cases i <;> decide
  rw [hw]
  refine Eq.trans ?_ val_1_224
  congr 1 <;> (funext i; fin_cases i <;> decide)
#print axioms triple_678_prime_power

end SunPower.ScaledValuation
