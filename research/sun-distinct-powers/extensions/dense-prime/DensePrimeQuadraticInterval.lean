import DensePrimeQuadraticAll
import DensePrimeIntervalUnits

/-! Public quadratic envelope for a translated interval of units. The
least-prime-factor restriction follows from the legal rows. -/
namespace DensePrime.QuadraticInterval

theorem rainbow {k d : ℕ} (hk : 4096 ≤ k) (hd : (k-1)^2 < d)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r : ZMod d) + ((i.val+1 : ℕ) : ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i =>
      ((r : ZMod d) + ((i.val+1 : ℕ) : ZMod d)) * (x (σ i) : ZMod d)) := by
  have hp : 0 < (k-1)^2 := Nat.pow_pos (by omega : 0 < k-1)
  have hm := IntervalUnits.offset_width_lt_minFac (by omega : 1 < d) (r : ZMod d) hu
  exact QuadraticAll.interval hk hd hm r x hx hu

#print axioms rainbow
end DensePrime.QuadraticInterval
