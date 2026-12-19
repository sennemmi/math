import DensePrimeLinearDirectionMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

/-! The analytic aggregation in the linear envelope. The finite
collision traces and arithmetic direction coding are explicit hypotheses. -/
namespace DensePrime.LinearAggregate

open DensePrime.LinearDirectionCutoff DensePrime.LinearDirectionMass

/-- Charge all directions once at 1/113 and use the primitive signed
short-direction mass on the filtered set. -/
theorem cutoff_mass {α : Type*} [DecidableEq α]
    (B : Finset α) (M : α → Nat) (hp : ∀ u∈B, 0<M u)
    (code : α → Code)
    (hi : Set.InjOn code (B.filter (fun u => M u<113) : Finset α))
    (hc : ∀ u∈B.filter (fun u => M u<113), height (code u)=M u)
    (hprim : ∀ u∈B.filter (fun u => M u<113), primitive (code u)) :
    (∑ u∈B, (1:ℚ)/(M u:ℚ)) ≤ (B.card:ℚ)/113+136 := by
  have H := short_mass_le (B.filter (fun u => M u<113)) code hi hprim
  have hsum : (∑ u∈B.filter (fun u => M u<113), surplus (M u)) =
      ∑ u∈B.filter (fun u => M u<113), surplus (height (code u)) := by
    apply Finset.sum_congr rfl
    intro u hu
    rw [hc u hu]
  rw [← hsum] at H
  exact (truncation B M hp).trans (add_le_add le_rfl H)


set_option maxHeartbeats 1000000 in
/-- Sum the separate geometric bounds. Each slope is coded only below cutoff. -/
theorem trace_aggregate {α : Type*} [DecidableEq α] {k : ℕ}
    (hk : 16000≤k) (P : Finset α) (hcard : P.card=k-1)
    (w : α → ℚ) (M : α → ℕ) (hpos : ∀ u∈P, 0<M u)
    (hw : ∀ u∈P, w u ≤ 2+(k:ℚ)*(1/64+2/1011)+(k:ℚ)/(M u:ℚ))
    (code : α → Code)
    (hi : Set.InjOn code (P.filter (fun u => M u<113) : Finset α))
    (hc : ∀ u∈P.filter (fun u => M u<113), height (code u)=M u)
    (hprim : ∀ u∈P.filter (fun u => M u<113), primitive (code u)) :
    (∑ u∈P,w u) ≤ (351/10000:ℚ)*(k:ℚ)*((k:ℚ)-1) := by
  let K : ℚ := k
  have Kbig : (16000:ℚ)≤K := by dsimp [K];exact_mod_cast hk
  have Kpos : 0≤K := by linarith
  have Spos : 0≤K-1 := by linarith
  have e : (P.card:ℚ)=K-1 := by rw [hcard,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  have hcut := cutoff_mass P M hpos code hi hc hprim
  rw [e] at hcut
  let b : ℚ := 2+K*(1/64+2/1011)
  have two : 2≤(2/16000:ℚ)*K := by linarith only [Kbig]
  have mass : 136≤(136/15999:ℚ)*(K-1) := by linarith only [Kbig]
  have bound : (2/16000+1/64+2/1011+1/113+136/15999:ℚ)≤351/10000 := by norm_num
  calc
    (∑ u∈P,w u) ≤ ∑ u∈P, (b+ K*(1/(M u:ℚ))) := by
      apply Finset.sum_le_sum
      intro u hu
      simpa only [b,K,mul_one_div] using hw u hu
    _ = (K-1)*b + K*(∑ u∈P, (1:ℚ)/(M u:ℚ)) := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,e,Finset.mul_sum]
    _ ≤ (K-1)*(2/16000*K+K*(1/64+2/1011)) +
        K*((K-1)/113+136/15999*(K-1)) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by dsimp [b]; linarith only [two]) Spos
      · exact mul_le_mul_of_nonneg_left (by linarith only [hcut,mass]) Kpos
    _ = (2/16000+1/64+2/1011+1/113+136/15999:ℚ)*K*(K-1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right bound Kpos) Spos

#print axioms trace_aggregate
end DensePrime.LinearAggregate
