import DensePrimeAntipodalOddDistance
import DensePrimeTwoHolePrimeTransfer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The one-antipodal-side construction transported to prime-field units,
plus the arithmetic of the three lawful intervals of length p−3. -/
namespace DensePrime.TwoHolePrimeBranches

open DensePrime.TwoHoleTransport DensePrime.BinaryCarry

/-- The three different positions of the interval leave these unordered
pairs of nonzero representatives. -/
def firstHole (p r : Nat) : Nat := if r=0 then p-2 else 1
def secondHole (p r : Nat) : Nat := if r=2 then 2 else p-1

theorem interval_holes {p r u : Nat} (hp : 7 ≤ p) (hr : r+(p-3) ≤ p-1)
    (hu₀ : 0 < u) (hu : u < p) :
    (r+1 ≤ u ∧ u ≤ r+(p-3)) ↔ u ≠ firstHole p r ∧ u ≠ secondHole p r := by
  unfold firstHole secondHole
  split <;> split <;> omega

/-- A prime p ≥ 7 cannot put the endpoint interval's ratio 2 in the
order-four kernel. This handles exactly the order obstruction rather
than claiming a contradiction from an upper bound on the order. -/
theorem endpoint_ratio_pow4_ne_one (p : Nat) [Fact p.Prime] (hp : 7 ≤ p) :
    (2:ZMod p)^4 ≠ 1 := by
  intro he
  have he' : ((15:ℤ):ZMod p)=0 := by
    push_cast
    linear_combination he
  have hd₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he'
  have hd : p ∣ (15:Nat) := by exact_mod_cast hd₁
  have hm : p ∣ (3:Nat)*5 := by exact hd
  have hprime : p.Prime := Fact.out
  rcases hprime.dvd_mul.mp hm with h | h
  · have := Nat.le_of_dvd (by decide : 0 < (3:Nat)) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < (5:Nat)) h
    omega

/-- A practical prime-field two-hole branch with one antipodal pair and
an arbitrary odd projected difference on the other side. -/
theorem prime_antipodal_odd_distance {p m b : Nat} [Fact p.Prime]
    (hsize : p-1=2*(2*m)) (hm : 0 < m) (hb : b<m) (c₀ cb : Bool) :
    ∃ E : ZMod (2*(2*m)) ≃ (ZMod p)ˣ,
      (∀ x y, E (x+y)=E x*E y) ∧
      Matching (·*·) (E (encode (2*m) 0 false)) (E (encode (2*m) 0 true))
        (E (encode (2*m) 0 c₀)) (E (encode (2*m) (2*b+1) cb)) := by
  have h := DensePrime.TwoHolePrimeTransfer.prime_unit_exponents p
  rw [hsize] at h
  obtain ⟨E,hE⟩ := h
  refine ⟨E,hE,multiplicative_coordinates E hE ?_⟩
  apply residue_matching
  · exact encode_lt (by omega) _
  · exact encode_lt (by omega) _
  · exact encode_lt (by omega) _
  · exact encode_lt (by omega) _
  · exact DensePrime.AntipodalOddDistance.antipodal_odd_distance hm hb c₀ cb

#print axioms interval_holes
#print axioms endpoint_ratio_pow4_ne_one
#print axioms prime_antipodal_odd_distance

end DensePrime.TwoHolePrimeBranches
