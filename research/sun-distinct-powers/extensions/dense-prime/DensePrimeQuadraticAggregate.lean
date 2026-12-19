import DensePrimeDirectionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-! The analytic aggregation in the quadratic envelope. The finite
collision traces and arithmetic direction coding are explicit hypotheses. -/
namespace DensePrime.QuadraticAggregate

open DensePrime.DirectionCutoff DensePrime.DirectionMass

/-- Charge all directions once at 1/58 and use the primitive signed
short-direction mass on the filtered set. -/
theorem cutoff_mass {α : Type*} [DecidableEq α]
    (B : Finset α) (M : α → Nat) (hp : ∀ u∈B, 0<M u)
    (code : α → Code)
    (hi : Set.InjOn code (B.filter (fun u => M u<58) : Finset α))
    (hc : ∀ u∈B.filter (fun u => M u<58), height (code u)=M u)
    (hprim : ∀ u∈B.filter (fun u => M u<58), primitive (code u)) :
    (∑ u∈B, (1:ℚ)/(M u:ℚ)) ≤ (B.card:ℚ)/58+69 := by
  have H := short_mass_le (B.filter (fun u => M u<58)) code hi hprim
  have hsum : (∑ u∈B.filter (fun u => M u<58), surplus (M u)) =
      ∑ u∈B.filter (fun u => M u<58), surplus (height (code u)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hc u hu]
  rw [← hsum] at H
  exact (truncation B M hp).trans (add_le_add le_rfl H)

private theorem numeric_aggregate {k : Nat} (hk : 4096≤k) :
    let K : ℚ := k
    K+(K-1)*(K/58+69) ≤ (344/10000:ℚ)*K*(K-1) := by
  dsimp only
  let K : ℚ := k
  change K+(K-1)*(K/58+69) ≤ (344/10000:ℚ)*K*(K-1)
  have hK : (4096:ℚ)≤K := by dsimp [K]; exact_mod_cast hk
  have hz : 0≤K-1 := by linarith
  have hp : 0≤K := by linarith
  have H₁ : K≤(K-1)*(K/4095) := by
    have hsmall : (1:ℚ)≤(K-1)/4095 := by linarith
    have he := mul_le_mul_of_nonneg_right hsmall hp
    nlinarith only [he]
  have H₂ : (69:ℚ)≤69*K/4096 := by linarith
  have H₃ := mul_le_mul_of_nonneg_left (add_le_add_left H₂ (K/58)) hz
  have hb : (1/4095+1/58+69/4096:ℚ)≤344/10000 := by norm_num
  calc
    _ ≤ (K-1)*(K/4095+K/58+69*K/4096) := by nlinarith only [H₁,H₃]
    _ = ((1/4095+1/58+69/4096:ℚ)*K)*(K-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hp) hz

/-- Combine the row trace bounds with the exact short-direction mass.
The directions are needed only on the exceptional set B; all other
indices contribute at most one each. -/
theorem trace_aggregate {α : Type*} [DecidableEq α] {k : Nat}
    (hk : 4096≤k) (P B : Finset α) (hBP : B⊆P) (hcard : P.card≤k)
    (w : α → ℚ) (M : α → Nat) (hp : ∀ u∈B, 0<M u)
    (hw : ∀ u∈B, w u≤1+((k:ℚ)-1)/(M u:ℚ))
    (hw₀ : ∀ u∈P, u∉B → w u≤1)
    (code : α → Code)
    (hi : Set.InjOn code (B.filter (fun u => M u<58) : Finset α))
    (hc : ∀ u∈B.filter (fun u => M u<58), height (code u)=M u)
    (hprim : ∀ u∈B.filter (fun u => M u<58), primitive (code u)) :
    (∑ u∈P, w u) ≤ (344/10000:ℚ)*(k:ℚ)*((k:ℚ)-1) := by
  have hcut := cutoff_mass B M hp code hi hc hprim
  have hf : P.filter (fun u => u∈B)=B := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hu => ⟨hBP hu,hu⟩⟩
  have hpK : (P.card:ℚ)≤k := by exact_mod_cast hcard
  have hBK : (B.card:ℚ)≤k := by exact_mod_cast (Finset.card_le_card hBP).trans hcard
  have hK : (4096:ℚ)≤k := by exact_mod_cast hk
  have hn : 0≤(k:ℚ)-1 := by linarith
  calc
    _ ≤ ∑ u∈P, ((1:ℚ)+ if u∈B then ((k:ℚ)-1)*((1:ℚ)/(M u:ℚ)) else 0) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases hb : u∈B
      · rw [if_pos hb, mul_one_div]
        exact hw u hb
      · simpa [if_neg hb] using hw₀ u hu hb
    _ = (P.card:ℚ)+((k:ℚ)-1)*(∑ u∈B, (1:ℚ)/(M u:ℚ)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, hf, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (k:ℚ)+((k:ℚ)-1)*((k:ℚ)/58+69) := by
      apply add_le_add hpK (mul_le_mul_of_nonneg_left _ hn)
      linarith only [hcut,hBK]
    _ ≤ _ := numeric_aggregate hk

#print axioms cutoff_mass
#print axioms trace_aggregate

end DensePrime.QuadraticAggregate
