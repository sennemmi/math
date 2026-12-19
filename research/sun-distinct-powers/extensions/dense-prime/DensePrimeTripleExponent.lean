import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Algebraic end of the triple/defect estimate in ROUND7_TRIPLE_768.md.
The concrete graph counts, integer profiles and summations remain separate. -/
namespace DensePrime.TripleExponent

theorem triple_slot_exponent {r δ γ s X y ell c D U : ℝ}
    (hδ : 0 ≤ δ) (hδγ : 2*δ ≤ γ) (hγ : 8*γ ≤ 1)
    (hs : r/16 ≤ s) (hD : 0 ≤ D) (hU : 0 ≤ U)
    (hbudget : D = 8*s-r/2-X-y-ell)
    (htrip : D ≥ 2*y-2*ell+c-U/2) :
    -s+γ*(X+y+ell+r/2)-(γ-δ)*U+δ*(y-ell+c/2)
      ≤ (-(1-8*γ)/16)*r := by
  have hp : y-ell+c/2 ≤ D/2+U/4 := by linarith only [htrip]
  have h₁ := mul_le_mul_of_nonneg_left hp hδ
  have h₂ := mul_nonneg (show 0 ≤ γ-δ/2 by linarith) hD
  have h₃ := mul_nonneg (show 0 ≤ γ-5*δ/4 by linarith) hU
  have he := congrArg (fun x : ℝ => γ*x) hbudget
  have hm := mul_le_mul_of_nonpos_left hs (show -1+8*γ ≤ 0 by linarith)
  nlinarith only [h₁,h₂,h₃,he,hm]

theorem explicit_triple_parameters :
    (2*(469/10000 : ℝ) < 1091/10000 ∧ (1091/10000 : ℝ) < 1/8 ∧
     min ((1-8*(1091/10000 : ℝ))/16) ((1-12*(469/10000 : ℝ))/16) = 159/20000)
    ∧ (2*(559/10000 : ℝ) < 591/5000 ∧ (591/5000 : ℝ) < 1/8 ∧
     min ((1-8*(591/5000 : ℝ))/16) ((1-12*(559/10000 : ℝ))/16) = 17/5000) := by
  norm_num [min_def]

#print axioms triple_slot_exponent
#print axioms explicit_triple_parameters

end DensePrime.TripleExponent
