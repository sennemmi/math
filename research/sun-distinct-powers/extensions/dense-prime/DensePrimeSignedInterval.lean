import DensePrimeSignedLargeModulus
import DensePrimeIntervalUnits

/-! The signed large-modulus matching in the public interval notation.
There is no separate primality, least-factor, or matching assumption. -/
namespace DensePrime.SignedInterval

theorem rainbow {k d : ℕ} (hk : 3 ≤ k) (hd : 2*(k-1)^(2*k) < d)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r : ZMod d) + ((i.val+1 : ℕ) : ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i =>
      ((r : ZMod d) + ((i.val+1 : ℕ) : ZMod d)) * (x (σ i) : ZMod d)) := by
  have hp : 0 < (k-1)^(2*k) := Nat.pow_pos (by omega : 0 < k-1)
  have hm := IntervalUnits.offset_width_lt_minFac (by omega : 1 < d) (r : ZMod d) hu
  have h' : ∀ i : Fin k, IsUnit ((r : ZMod d) + (((i.val:ℤ)+1 : ℤ) : ZMod d)) := by
    intro i
    simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one] using hu i
  obtain ⟨σ,H⟩ := SignedLargeModulus.rainbow hk hd hm r x hx h'
  refine ⟨σ,?_⟩
  change Function.Injective (fun i : Fin k =>
    ((r : ZMod d) + (((i.val:ℤ)+1 : ℤ) : ZMod d)) * (x (σ i) : ZMod d)) at H
  simpa only [Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add,Nat.cast_one] using H
#print axioms rainbow
end DensePrime.SignedInterval
