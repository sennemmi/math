import ShiftedTriplePrime
import ShiftedTripleZMod

namespace SunDistinctPowers.EightLocal
open SunPower.ScaledValuation

private theorem prime_of_small_and_minFac {d : ℕ} (h : 9 < d.minFac)
    (hd : d ≤ 64) (hd₀ : 0 < d) : d.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self hd₀ hp
  have hlarge : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two] at hsq
  omega

theorem triple_456_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Fin 3 → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((4+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  by_cases hlarge : 36 < d
  · apply triple_456_zmod hlarge _ x
    intro i
    exact (Nat.coprime_of_lt_minFac (by omega) (by have := i.isLt; omega)).symm
  · letI : Fact d.Prime := ⟨prime_of_small_and_minFac hmin (by omega) (by omega)⟩
    have hdp : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have hx' : Function.Injective (fun i => (x i : ZMod d)) := Units.val_injective.comp hx
    have h := @triple_456_prime_power d 0 _ hdp
    have he : d^(0+1) = d := pow_one d
    rw [he] at h
    exact h (fun i => (x i : ZMod d)) hx'
#print axioms triple_456_all_allowed

theorem triple_567_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Fin 3 → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((5+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  by_cases hlarge : 49 < d
  · apply triple_567_zmod hlarge _ x
    intro i
    exact (Nat.coprime_of_lt_minFac (by omega) (by have := i.isLt; omega)).symm
  · letI : Fact d.Prime := ⟨prime_of_small_and_minFac hmin (by omega) (by omega)⟩
    have hdp : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have hx' : Function.Injective (fun i => (x i : ZMod d)) := Units.val_injective.comp hx
    have h := @triple_567_prime_power d 0 _ hdp
    have he : d^(0+1) = d := pow_one d
    rw [he] at h
    exact h (fun i => (x i : ZMod d)) hx'
#print axioms triple_567_all_allowed

theorem triple_678_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Fin 3 → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm (Fin 3), Function.Injective
      (fun i => ((6+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  by_cases hlarge : 64 < d
  · apply triple_678_zmod hlarge _ x
    intro i
    exact (Nat.coprime_of_lt_minFac (by omega) (by have := i.isLt; omega)).symm
  · letI : Fact d.Prime := ⟨prime_of_small_and_minFac hmin (by omega) (by omega)⟩
    have hdp : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have hx' : Function.Injective (fun i => (x i : ZMod d)) := Units.val_injective.comp hx
    have h := @triple_678_prime_power d 0 _ hdp
    have he : d^(0+1) = d := pow_one d
    rw [he] at h
    exact h (fun i => (x i : ZMod d)) hx'
#print axioms triple_678_all_allowed

end SunDistinctPowers.EightLocal
