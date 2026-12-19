import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

open scoped BigOperators

/-! Make finite signed potentials globally distinct by positive scaling
on components. Ratios within a component are preserved; no reduction
from the resulting real potentials back to the residue ring is asserted. -/
namespace DensePrime.SignedGainSeparation

private theorem pow_mono (B : ℝ) (hB : 1≤B) {i j : Nat} (hij : i≤j) :
    B^i≤B^j := by
  have he : j=i+(j-i) := by omega
  have hn : 0≤B := le_trans (by norm_num) hB
  have hpow (s : Nat) : (1:ℝ)≤B^s := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      have hz : 0≤B^s := pow_nonneg hn _
      simpa only [one_mul] using
        (mul_le_mul ih hB (show (0:ℝ)≤1 by norm_num) hz)
  calc
    B^i = B^i * 1 := by simp
    _ ≤ B^i * B^(j-i) := mul_le_mul_of_nonneg_left (hpow _) (pow_nonneg hn _)
    _ = B^j := by rw [← pow_add,← he]

/-- Multiply each fibre by a common positive real scale, preserving
its signed ratios and separating the absolute values of different fibres. -/
theorem separate_components {V : Type*} [Fintype V] {n : Nat}
    (c : V → Fin n) (P : V → ℝ) (hP : ∀ v, P v≠0)
    (hinj : ∀ a b, c a=c b → P a=P b → a=b) :
    ∃ Q : V → ℝ, Function.Injective Q ∧ (∀ v, Q v≠0) ∧
      ∀ a b, c a=c b → Q b*P a=P b*Q a := by
  classical
  let w (v : V) := (abs (P v)) + ((abs (P v)))⁻¹
  let S : ℝ := 2+∑ v, w v
  let B : ℝ := S^2
  let Q (v : V) := P v*B^(c v).val
  have hwp (v : V) : 0≤w v :=
    add_nonneg (abs_nonneg _) (inv_nonneg.mpr (abs_nonneg _))
  have hsum : 0≤∑ v, w v := Finset.sum_nonneg (fun v _ => hwp v)
  have hS : 1<S := by dsimp [S]; linarith
  have hSp : 0<S := by linarith
  have hB : 1≤B := by
    change 1≤S^2
    have hh := mul_le_mul (le_of_lt hS) (le_of_lt hS) (show (0:ℝ)≤1 by norm_num) hSp.le
    simpa only [one_mul,pow_two] using hh
  have hBp : 0<B := by linarith
  have hterm (v : V) : w v≤∑ u, w u :=
    Finset.single_le_sum (fun u _ => hwp u) (Finset.mem_univ v)
  have upper (v : V) : (abs (P v))<S := by
    have ht := hterm v
    have hi : 0≤((abs (P v)))⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    dsimp [w] at ht
    dsimp [S]
    linarith
  have reciprocal (v : V) : ((abs (P v)))⁻¹<S := by
    have ht := hterm v
    have hh := abs_nonneg (P v)
    dsimp [w] at ht
    dsimp [S]
    linarith
  have ap (v : V) : 0< (abs (P v)) := abs_pos.mpr (hP v)
  have lower_step (v : V) : S< (abs (P v))*B := by
    have hh := mul_lt_mul_of_pos_right (reciprocal v) (ap v)
    rw [inv_mul_cancel₀ (ne_of_gt (ap v))] at hh
    calc
      S = 1*S := by simp
      _ < (S*(abs (P v)))*S := mul_lt_mul_of_pos_right hh hSp
      _ = (abs (P v))*B := by dsimp [B]; ring
  have abs_Q (v : V) : (abs (Q v))=(abs (P v))*B^(c v).val := by
    dsimp [Q]
    rw [abs_mul,abs_of_pos (pow_pos hBp _)]
  have different (a b : V) (hc : (c a).val<(c b).val) : (abs (Q a))< (abs (Q b)) := by
    rw [abs_Q,abs_Q]
    calc
      _ < S*B^(c a).val := mul_lt_mul_of_pos_right (upper a) (pow_pos hBp _)
      _ < ((abs (P b))*B)*B^(c a).val := mul_lt_mul_of_pos_right (lower_step b) (pow_pos hBp _)
      _ = (abs (P b))*B^((c a).val+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mono B hB (by omega)) (abs_nonneg _)
  refine ⟨Q, ?_, fun v => mul_ne_zero (hP v) (ne_of_gt (pow_pos hBp _)), ?_⟩
  · intro a b H
    rcases lt_trichotomy (c a).val (c b).val with lt | eq | gt
    · exact False.elim ((ne_of_lt (different a b lt)) (congrArg abs H))
    · have hc : c a=c b := Fin.ext eq
      apply hinj a b hc
      apply mul_right_cancel₀ (ne_of_gt (pow_pos hBp (c a).val))
      change P a*B^(c a).val=P b*B^(c b).val at H
      rwa [← hc] at H
    · exact False.elim ((ne_of_lt (different b a gt)) (congrArg abs H.symm))
  · intro a b hc
    dsimp [Q]
    rw [hc]
    ring

#print axioms separate_components

end DensePrime.SignedGainSeparation
