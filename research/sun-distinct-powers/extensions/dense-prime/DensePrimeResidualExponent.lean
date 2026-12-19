import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The final arithmetic of Round 7's closed-slot budget. The graph
count giving the budget is a separately stated hypothesis here. -/
namespace DensePrime.ResidualExponent

/-- Distinctials of the two residual regimes with the common-pair
factorials already taken out. (X=x+w), (L) counts large good blocks
in the third factor, and (s=-E_0). -/
theorem closed_slot_exponent {r δ γ s X y L : ℝ}
    (hδ : 0 ≤ δ) (hδγ : δ ≤ γ) (hmargin : 12*δ+8*γ ≤ 1)
    (hs : r/16 ≤ s) (hX : X ≤ 4*s) (hy : y ≤ 2*s)
    (hL : L ≤ r/2-y) (hbudget : X+y+L ≤ 8*s-r/2) (hL0 : 0 ≤ L) :
    -s+(2*δ+γ)*(X+y)+(γ-δ)*L+γ*r/2 ≤
      max (-(1/16-γ/2)*r) (-(1/4-3*δ-2*γ)*r) := by
  let A := 2*δ+γ
  let B := γ-δ
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hAB : B ≤ A := by dsimp [A,B]; linarith
  change -s+A*(X+y)+B*L+γ*r/2 ≤ _
  by_cases h : s ≤ r/4
  · have hstep : -s+A*(X+y)+B*L+γ*r/2 ≤
        (-1+8*A)*s-δ*r := by
      have h₁ := mul_le_mul_of_nonneg_right hAB hL0
      have h₂ := mul_le_mul_of_nonneg_left hbudget hA
      dsimp [A,B] at h₁ h₂ ⊢
      nlinarith only [h₁,h₂]
    apply hstep.trans
    by_cases ht : 0 ≤ -1+8*A
    · apply le_trans _ (le_max_right _ _)
      have hh := mul_le_mul_of_nonneg_left h ht
      dsimp [A] at hh ⊢
      nlinarith only [hh]
    · apply le_trans _ (le_max_left _ _)
      have hh := mul_le_mul_of_nonpos_left hs (le_of_lt (lt_of_not_ge ht))
      dsimp [A] at hh ⊢
      nlinarith only [hh]
  · have hd : 0 ≤ A-B := by linarith
    have hstep : -s+A*(X+y)+B*L+γ*r/2 ≤
        (-1+14*δ+4*γ)*s+(γ-δ/2)*r := by
      have h₁ := mul_le_mul_of_nonneg_left hL hB
      have h₂ := mul_le_mul_of_nonneg_left hX hA
      have h₃ := mul_le_mul_of_nonneg_left hy hd
      dsimp [A,B] at h₁ h₂ h₃ ⊢
      nlinarith only [h₁,h₂,h₃]
    have hn : -1+14*δ+4*γ ≤ 0 := by linarith
    apply hstep.trans
    apply le_trans _ (le_max_right _ _)
    have hh := mul_le_mul_of_nonpos_left (le_of_lt (lt_of_not_ge h)) hn
    nlinarith only [hh]

theorem new_threshold_parameters :
    (0 : ℝ) ≤ 4/125 ∧ (4/125 : ℝ) ≤ 371/5000 ∧
      (371/5000 : ℝ)/2-4/125=51/10000 ∧
      min (1/16-(371/5000 : ℝ)/2) (1/4-3*(4/125 : ℝ)-2*(371/5000 : ℝ))=7/1250 := by
  norm_num [min_def]

#print axioms closed_slot_exponent
#print axioms new_threshold_parameters

end DensePrime.ResidualExponent
