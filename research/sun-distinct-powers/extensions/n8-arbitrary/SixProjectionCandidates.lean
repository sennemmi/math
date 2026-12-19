import EightShortCutoff
import EightProjectionMatching

namespace SunDistinctPowers.EightLocal
open SunPower.ScaledValuation

/-- Any small composite allowed six-slot modulus has one of exactly
these seven possible least prime divisors. -/
theorem six_small_composite_minFac {d : ℕ} (hd : 1 < d) (hD : d ≤ 1296)
    (hmin : 9 < d.minFac) (hprime : ¬ d.Prime) :
    d.minFac ∈ ([11,13,17,19,23,29,31] : List ℕ) := by
  have h := Nat.minFac_sq_le_self (by omega : 0 < d) hprime
  have hp := Nat.minFac_prime (by omega : d ≠ 1)
  have h36 : d.minFac ≤ 36 := by
    by_contra h
    have hh : 37*37 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_two] at *
    omega
  generalize he : d.minFac = p at hmin h36 hp ⊢
  interval_cases p <;> norm_num at hp ⊢

/-- The six-slot remaining finite work can be done at single prime
moduli on multisets, rather than on normalized mixed-order tuples. -/
theorem six_all_allowed_of_multiset_certificate
    (H : ∀ p ∈ ([11,13,17,19,23,29,31] : List ℕ),
      ∀ x : Fin 6 → (ZMod p)ˣ,
        ∃ σ : Equiv.Perm (Fin 6), Function.Injective
          (fun i => ((i.val+1 : ℕ) : ZMod p) * (x (σ i) : ZMod p)))
    {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Fin 6 → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d)) := by
  by_cases hds : d ≤ 1296
  · by_cases hP : d.Prime
    · let : Fact d.Prime := ⟨hP⟩
      have hp9 : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
      have ht := @six_prime_power_local d 0 _ hp9
      have he : d^(0+1) = d := pow_one d
      rw [he] at ht
      exact ht (fun i => (x i : ZMod d)) (Units.val_injective.comp hx)
    · exact matching_via_unit_projection (Nat.minFac_dvd d) (H _ (six_small_composite_minFac hd hds hmin hP)) x
  · exact consecutive_matching_above_short_cutoff (by decide : 6 ≤ 6) (by decide)
      (by change 1296 < d; omega) hmin x hx

#print axioms six_small_composite_minFac
#print axioms six_all_allowed_of_multiset_certificate
end SunDistinctPowers.EightLocal
