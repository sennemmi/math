import DensePrimeLiftRealization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! Exact arithmetic for the half-length case. The ordinary sum of the
path vertices and the signed discrepancy of the two low-colour sums are
explicit inputs to the final bridge, not implicit multiset assumptions. -/
namespace DensePrime.EvenClosedCarry

open scoped BigOperators
open DensePrime.BinaryCarry DensePrime.LiftRealization

def carryNat (H u v : Nat) : Nat := if H ≤ u+v then 1 else 0

theorem carry_decompose {H u v : Nat} (hu : u<H) (hv : v<H) :
    u+v = (u+v)%H + H*carryNat H u v := by
  by_cases h : H≤u+v
  · rw [carryNat,if_pos h,Nat.mul_one,Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [carryNat,if_neg h,Nat.mul_zero,add_zero,Nat.mod_eq_of_lt (by omega)]

theorem carryNat_cast (H u v : Nat) :
    (carryNat H u v : ZMod 2) = bitVal (carry H u v) := by
  by_cases h : H≤u+v <;> simp [carryNat,carry,bitVal,h]

theorem path_edge_sum (V : Nat → Nat) (l : Nat) :
    (∑ i ∈ Finset.range l, (V i+V (i+1))) + V 0 + V l =
      2 * (∑ i ∈ Finset.range (l+1), V i) := by
  induction l with
  | zero => simp [two_mul]
  | succ l ih =>
    rw [Finset.sum_range_succ (n:=l), Finset.sum_range_succ (n:=l+1)]
    omega

theorem exact_sum (H l : Nat) (V label : Nat → Nat)
    (hV : ∀ i, i≤l → V i<H)
    (hL : ∀ i, i<l → (V i+V (i+1))%H=label i) :
    (∑ i ∈ Finset.range l, (V i+V (i+1))) =
      (∑ i ∈ Finset.range l, label i) +
        H*(∑ i ∈ Finset.range l, carryNat H (V i) (V (i+1))) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hil := Finset.mem_range.mp hi
  rw [← hL i hil]
  exact carry_decompose (hV i (by omega)) (hV (i+1) (by omega))

/-- Equality of ordinary vertex totals and endpoints, together with a
difference of one modulus in the ordinary low-colour totals, toggles
the parity of the carry sum. -/
theorem toggle {H l : Nat} (hH : 0<H) (V W F G : Nat → Nat)
    (hV : ∀ i, i≤l → V i<H) (hW : ∀ i, i≤l → W i<H)
    (hF : ∀ i, i<l → (V i+V (i+1))%H=F i)
    (hG : ∀ i, i<l → (W i+W (i+1))%H=G i)
    (hstart : V 0=W 0) (hend : V l=W l)
    (hvertex : (∑ i ∈ Finset.range (l+1), V i) =
      ∑ i ∈ Finset.range (l+1), W i)
    (hcolour :
      (∑ i ∈ Finset.range l, F i) + H = (∑ i ∈ Finset.range l, G i) ∨
      (∑ i ∈ Finset.range l, G i) + H = (∑ i ∈ Finset.range l, F i)) :
    (∑ i ∈ Finset.range l, bitVal (carry H (V i) (V (i+1)))) +
      (∑ i ∈ Finset.range l, bitVal (carry H (W i) (W (i+1)))) = (1 : ZMod 2) := by
  have e₁ := path_edge_sum V l
  have e₂ := path_edge_sum W l
  rw [hstart,hend,hvertex] at e₁
  have e : (∑ i ∈ Finset.range l, (V i+V (i+1))) =
      ∑ i ∈ Finset.range l, (W i+W (i+1)) := by omega
  rw [exact_sum H l V F hV hF,exact_sum H l W G hW hG] at e
  let A := ∑ i ∈ Finset.range l, carryNat H (V i) (V (i+1))
  let B := ∑ i ∈ Finset.range l, carryNat H (W i) (W (i+1))
  have h2 (z : ZMod 2) : z+z=0 := by
    rw [← two_mul, show (2:ZMod 2)=0 by decide, zero_mul]
  have ht (X Y : Nat) (h : X=Y+1) : (X : ZMod 2)+(Y : ZMod 2)=1 := by
    rw [h,Nat.cast_add,Nat.cast_one,add_comm (Y : ZMod 2) 1,add_assoc,h2,add_zero]
  rw [← Finset.sum_congr rfl (fun i _ => carryNat_cast H (V i) (V (i+1))),
    ← Finset.sum_congr rfl (fun i _ => carryNat_cast H (W i) (W (i+1))),
    ← Nat.cast_sum,← Nat.cast_sum]
  change (A : ZMod 2)+(B : ZMod 2)=1
  rcases hcolour with h | h
  · apply ht
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [A,B]
    omega
  · rw [add_comm]
    apply ht
    apply Nat.eq_of_mul_eq_mul_left hH
    rw [Nat.mul_add,Nat.mul_one]
    dsimp [A,B]
    omega

#print axioms exact_sum
#print axioms toggle

end DensePrime.EvenClosedCarry
