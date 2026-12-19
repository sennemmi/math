import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-! The finite numerical cutoff of the positive/negative primitive
slope sum; independently, an exact truncation inequality for any
finite weighted direction set. -/
open scoped BigOperators
namespace DensePrime.LinearDirectionCutoff

def shells (m : Nat) : Nat := ((List.range m).filter (fun a => 0<a ∧ a.Coprime m)).length
def tick (m : Nat) : Nat := (100000*(113-m))/(113*m)+1
def upperMass : Nat :=
  2*tick 1 + 4*((List.range 111).map (fun j => shells (j+2)*tick (j+2))).sum

-- Aggregate integer outward rounding, rather than a large nested
-- rational product with changing denominators.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
theorem upperMass_lt : upperMass<13600000 := by decide

def surplus (m : Nat) : ℚ := 1/(m:ℚ)-1/113

theorem tick_upper {m : Nat} (hm : 0<m) (hM : m≤113) :
    surplus m ≤ (tick m:ℚ)/100000 := by
  have hd : 0<113*m := Nat.mul_pos (by decide) hm
  have hdiv := Nat.mod_add_div (100000*(113-m)) (113*m)
  have hmod := Nat.mod_lt (100000*(113-m)) hd
  have H : 100000*(113-m) ≤ (113*m)*tick m := by
    unfold tick
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have hQ : (100000:ℚ)*(113-(m:ℚ))≤(113*(m:ℚ))*(tick m:ℚ) := by
    have Hcast : (((100000:Nat)*(113-m):Nat):ℚ)≤((113*m*tick m:Nat):ℚ) := by
      exact_mod_cast H
    simpa only [Nat.cast_mul,Nat.cast_sub hM,Nat.cast_ofNat] using Hcast
  have hmQ : (0:ℚ)<m := by exact_mod_cast hm
  have hEq : surplus m*(113*(m:ℚ))=113-m := by
    unfold surplus
    field_simp [ne_of_gt hmQ] <;> ring
  apply (le_div_iff₀ (by decide : (0:ℚ)<100000)).mpr
  have scaled : surplus m*100000*(113*(m:ℚ))≤(tick m:ℚ)*(113*(m:ℚ)) := calc
    surplus m*100000*(113*(m:ℚ)) = (surplus m*(113*(m:ℚ)))*100000 := by ring
    _ = 100000*(113-(m:ℚ)) := by rw [hEq,mul_comm]
    _ ≤ (113*(m:ℚ))*(tick m:ℚ) := hQ
    _ = (tick m:ℚ)*(113*(m:ℚ)) := by ring
  by_contra! Hbad
  exact (not_lt_of_ge scaled) (mul_lt_mul_of_pos_right Hbad (by positivity))

/-- Each large direction pays the cutoff once; only the small exceptional
directions need any additional counting. -/
theorem truncation {α : Type*} [DecidableEq α]
    (P : Finset α) (M : α → Nat) (hM : ∀ a∈P, 0<M a) :
    (∑ a∈P, (1:ℚ)/(M a:ℚ)) ≤
      (P.card:ℚ)/113 + ∑ a∈P.filter (fun a => M a<113), surplus (M a) := by
  classical
  have h (a : α) (ha : a∈P) :
      (1:ℚ)/(M a:ℚ) ≤ 1/113 + if M a<113 then surplus (M a) else 0 := by
    by_cases t : M a<113
    · rw [if_pos t,surplus]
      ring_nf <;> exact le_rfl
    · rw [if_neg t,add_zero]
      apply one_div_le_one_div_of_le (by decide)
      exact_mod_cast (show 113≤M a by omega)
  calc
    _ ≤ ∑ a∈P, ((1:ℚ)/113 + if M a<113 then surplus (M a) else 0) :=
      Finset.sum_le_sum h
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      ring

#print axioms upperMass_lt
#print axioms tick_upper
#print axioms truncation

end DensePrime.LinearDirectionCutoff
