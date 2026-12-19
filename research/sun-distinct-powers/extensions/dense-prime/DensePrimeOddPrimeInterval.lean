import DensePrimeOddTwoHoleAll
import DensePrimePrimeIntervalTwoHole
import DensePrimeTwoHolePrimeTransfer

/-! For primes congruent to three modulo four, the construction actually allows
arbitrary pairs of deleted rows as well as arbitrary pairs of deleted columns.
The interval theorem is its direct corollary on the actual input finset. -/
namespace DensePrime.OddPrimeInterval

open DensePrime.TwoHoleTransport

theorem board {p : ℕ} [Fact p.Prime] (hp : p%4=3)
    (a b c d : (ZMod p)ˣ) (hab : a≠b) (hcd : c≠d) :
    Matching (·*·) a b c d := by
  let h := (p-1)/2
  have hg : p-1=2*h := by dsimp [h]; omega
  have hh : h%2=1 := by dsimp [h]; omega
  have ex := DensePrime.TwoHolePrimeTransfer.prime_unit_exponents p
  rw [hg] at ex
  obtain ⟨E,mul⟩ := ex
  let x := E.symm a
  let y := E.symm b
  let z := E.symm c
  let w := E.symm d
  have xy : x≠y := fun e => hab (E.symm.injective e)
  have zw : z≠w := fun e => hcd (E.symm.injective e)
  have M := DensePrime.OddTwoHoleAll.all_two_holes hh x y z w xy zw
  have B := multiplicative_coordinates E mul M
  simpa only [x,y,z,w,Equiv.apply_symm_apply] using B

theorem interval {p r : ℕ} [Fact p.Prime] (hp : 7≤p) (hmod : p%4=3)
    (hr : r+(p-3)≤p-1) (X : Finset (ZMod p)ˣ) (hX : X.card=p-3) :
    ∃ f : PrimeIntervalTwoHole.Interval p r → {x : (ZMod p)ˣ // x ∈ X},
      Function.Bijective f ∧ Function.Injective (fun i => i.val*(f i).val) :=
  PrimeIntervalTwoHole.interval_matching hp hr X hX
    (fun a b c d hab hcd _ => board hmod a b c d hab hcd)

#print axioms board
#print axioms interval

end DensePrime.OddPrimeInterval
