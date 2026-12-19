import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Four-clique deletion and avoidance. The recurrence and the lopsided
probability comparison are named hypotheses; no probabilistic
independence is assumed. -/
namespace DensePrime.CliqueLLL

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def IsClique (N : α → Finset α) (L : Finset α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ L → b ∈ L → a ≠ b → a ∈ N b

def Deletion (N : α → Finset α) (p : ℝ) (Q : Finset α → ℝ) : Prop :=
  ∀ (S : Finset α) (e : α), e ∈ S → Q S = Q (S.erase e) - p * Q (S \ N e)

/-- Deleting a clique adds one term for each of its members in the active set.
The hypothesis used is just the one-vertex deletion recurrence. -/
theorem clique_delete_eq {N : α → Finset α} {p : ℝ} {Q : Finset α → ℝ}
    (hD : Deletion N p Q) (T L : Finset α) (hL : IsClique N L) :
    Q (T \ L) = Q T + ∑ a ∈ T ∩ L, p * Q (T \ N a) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert a L ha ih =>
    have hsmall : IsClique N L :=
      fun _ _ hx hy hne => hL (Finset.mem_insert_of_mem hx) (Finset.mem_insert_of_mem hy) hne
    have hleft : T \ insert a L = (T \ L).erase a := by
      ext x
      simp [not_or, and_assoc, and_left_comm, and_comm]
    by_cases hat : a ∈ T
    · have hin : a ∈ T \ L := Finset.mem_sdiff.mpr ⟨hat, ha⟩
      have hLn : L ⊆ N a := by
        intro x hx
        exact hL (Finset.mem_insert_of_mem hx) (by simp)
          (fun e => ha (e ▸ hx))
      have htwice : (T \ L) \ N a = T \ N a := by
        ext x
        simp only [Finset.mem_sdiff]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,
          fun h => ⟨⟨h.1,fun hx => h.2 (hLn hx)⟩,h.2⟩⟩
      have hinter : T ∩ insert a L = insert a (T ∩ L) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert]
        by_cases h : x = a <;> simp_all
      have han : a ∉ T ∩ L := fun h => ha (Finset.mem_inter.mp h).2
      have hrec := hD (T \ L) a hin
      rw [htwice] at hrec
      rw [hleft, hinter, Finset.sum_insert han]
      linarith only [hrec, ih hsmall]
    · have herase : (T \ L).erase a = T \ L := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff]
        by_cases h : x = a <;> simp_all
      have hinter : T ∩ insert a L = T ∩ L := by
        ext x
        simp only [Finset.mem_inter,Finset.mem_insert]
        by_cases h : x = a <;> simp_all
      rw [hleft, herase, hinter]
      exact ih hsmall

/-- A one-clique deletion bound at a set where all vertex ratios are controlled. -/
theorem clique_delete_bound {N : α → Finset α} {p μ : ℝ}
    {Q : Finset α → ℝ} (hD : Deletion N p Q) (hμ : 0 ≤ μ)
    (T L : Finset α) (hL : IsClique N L) (K : ℕ) (hK : L.card ≤ K)
    (hT : 0 ≤ Q T) (hRatio : ∀ a ∈ T, p * Q (T \ N a) ≤ μ * Q T) :
    Q (T \ L) ≤ Q T * (1 + (K : ℝ) * μ) := by
  rw [clique_delete_eq hD T L hL]
  have hcN : (T ∩ L).card ≤ K :=
    (Finset.card_le_card (fun _ h => (Finset.mem_inter.mp h).2)).trans hK
  have hc : ((T ∩ L).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcN
  have hsum : (∑ a ∈ T ∩ L, p * Q (T \ N a)) ≤
      ∑ _a ∈ T ∩ L, μ * Q T :=
    Finset.sum_le_sum (fun a ha => hRatio a (Finset.mem_inter.mp ha).1)
  calc
    _ ≤ Q T + ∑ _a ∈ T ∩ L, μ * Q T := add_le_add (le_refl _) hsum
    _ = Q T + ((T ∩ L).card : ℝ) * (μ * Q T) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q T + (K : ℝ) * (μ * Q T) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hc (mul_nonneg hμ hT))
    _ = _ := by ring

/-- Positivity and a uniform deletion ratio for a four-clique cover of every
closed neighbourhood. The cliques need not be disjoint. -/
theorem four_clique_positive {N L₁ L₂ L₃ L₄ : α → Finset α} {p μ : ℝ} {R C : ℕ}
    {Q : Finset α → ℝ} (hp : 0 ≤ p) (hμ : 0 ≤ μ)
    (hself : ∀ a, a ∈ N a)
    (hcover : ∀ a, N a = ((L₁ a ∪ L₂ a) ∪ L₃ a) ∪ L₄ a)
    (hc₁ : ∀ a, IsClique N (L₁ a)) (hc₂ : ∀ a, IsClique N (L₂ a))
    (hc₃ : ∀ a, IsClique N (L₃ a)) (hc₄ : ∀ a, IsClique N (L₄ a))
    (hk₁ : ∀ a, (L₁ a).card ≤ R) (hk₂ : ∀ a, (L₂ a).card ≤ R)
    (hk₃ : ∀ a, (L₃ a).card ≤ C) (hk₄ : ∀ a, (L₄ a).card ≤ C)
    (hbudget : p * (1 + μ) * (1 + (R : ℝ) * μ)^2 * (1 + (C : ℝ) * μ)^2 ≤ μ)
    (hzero : 0 < Q ∅) (hD : Deletion N p Q) (S : Finset α) :
    0 < Q S ∧ ∀ a ∈ S, p * Q (S \ N a) ≤ μ * Q S := by
  refine S.strongInductionOn ?_
  intro S ih
  by_cases hs : S = ∅
  · subst S
    exact ⟨hzero, fun a ha => (Finset.notMem_empty a ha).elim⟩
  · have oneStep : ∀ a ∈ S, 0 < Q S ∧ p * Q (S \ N a) ≤ μ * Q S := by
      intro a ha
      let T := S.erase a
      let T₁ := T \ L₁ a
      let T₂ := T₁ \ L₂ a
      let T₃ := T₂ \ L₃ a
      let T₄ := T₃ \ L₄ a
      have ht : T ⊂ S := Finset.erase_ssubset ha
      have hsub (U L : Finset α) : U \ L ⊆ U :=
        fun _ h => (Finset.mem_sdiff.mp h).1
      have ht₁ : T₁ ⊂ S := lt_of_le_of_lt (hsub T _) ht
      have ht₂ : T₂ ⊂ S := lt_of_le_of_lt (hsub T₁ _) ht₁
      have ht₃ : T₃ ⊂ S := lt_of_le_of_lt (hsub T₂ _) ht₂
      obtain ⟨hq,hr⟩ := ih T ht
      obtain ⟨hq₁,hr₁⟩ := ih T₁ ht₁
      obtain ⟨hq₂,hr₂⟩ := ih T₂ ht₂
      obtain ⟨hq₃,hr₃⟩ := ih T₃ ht₃
      let r : ℝ := 1 + (R : ℝ) * μ
      let c : ℝ := 1 + (C : ℝ) * μ
      have hrp : 0 ≤ r := add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hμ)
      have hcp : 0 ≤ c := add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hμ)
      have h₁ : Q T₁ ≤ Q T * r :=
        clique_delete_bound hD hμ T _ (hc₁ a) R (hk₁ a) hq.le hr
      have h₂ : Q T₂ ≤ Q T₁ * r :=
        clique_delete_bound hD hμ T₁ _ (hc₂ a) R (hk₂ a) hq₁.le hr₁
      have h₃ : Q T₃ ≤ Q T₂ * c :=
        clique_delete_bound hD hμ T₂ _ (hc₃ a) C (hk₃ a) hq₂.le hr₂
      have h₄ : Q T₄ ≤ Q T₃ * c :=
        clique_delete_bound hD hμ T₃ _ (hc₄ a) C (hk₄ a) hq₃.le hr₃
      have heq : S \ N a = T₄ := by
        have hcut : S \ N a = T \ N a := by
          ext x
          simp only [T,Finset.mem_erase,Finset.mem_sdiff]
          constructor
          · rintro ⟨hx,hn⟩
            exact ⟨⟨fun e => hn (e.symm ▸ hself a),hx⟩,hn⟩
          · rintro ⟨⟨_,hx⟩,hn⟩
            exact ⟨hx,hn⟩
        rw [hcut,hcover]
        ext x
        simp [T₄,T₃,T₂,T₁,not_or,and_assoc,and_comm,and_left_comm]
      have hqu : Q (S \ N a) ≤ Q T * (r^2 * c^2) := by
        rw [heq]
        calc
          _ ≤ Q T₃ * c := h₄
          _ ≤ (Q T₂ * c) * c := mul_le_mul_of_nonneg_right h₃ hcp
          _ ≤ ((Q T₁ * r) * c) * c :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hcp) hcp
          _ ≤ (((Q T * r) * r) * c) * c := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ hrp) hcp) hcp
          _ = _ := by ring
      have hpm : 0 ≤ p * (1+μ) := mul_nonneg hp (add_nonneg zero_le_one hμ)
      have hweighted : (1+μ)*(p*Q (S \ N a)) ≤ μ*Q T := by
        calc
          _ = (p*(1+μ))*Q (S \ N a) := by ring
          _ ≤ (p*(1+μ))*(Q T*(r^2*c^2)) := mul_le_mul_of_nonneg_left hqu hpm
          _ = (p*(1+μ)*r^2*c^2)*Q T := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hbudget hq.le
      have hlt : p * Q (S \ N a) < Q T := by
        by_contra! h
        have h' := mul_le_mul_of_nonneg_left h (add_nonneg zero_le_one hμ)
        have hall := h'.trans hweighted
        rw [add_mul,one_mul] at hall
        linarith only [hall,hq]
      rw [hD S a ha]
      change 0 < Q T - p * Q (S \ N a) ∧
        p * Q (S \ N a) ≤ μ * (Q T - p * Q (S \ N a))
      refine ⟨sub_pos.mpr hlt,?_⟩
      calc
        _ = (1+μ)*(p*Q (S \ N a)) - μ*(p*Q (S \ N a)) := by ring
        _ ≤ μ*Q T - μ*(p*Q (S \ N a)) := sub_le_sub_right hweighted _
        _ = _ := by ring
    obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact ⟨(oneStep a ha).1, fun b hb => (oneStep b hb).2⟩

/-- The lopsided avoidance comparison forces the ratio H/Q to increase under
adding events. This is the finite-set induction after polynomial positivity. -/
theorem avoidance_ratio_mono {N : α → Finset α} {p : ℝ} {H Q : Finset α → ℝ}
    (hp : 0 ≤ p) (hself : ∀ a, a ∈ N a) (hq : ∀ S, 0 < Q S)
    (hD : Deletion N p Q)
    (hH : ∀ S a, a ∈ S → H (S.erase a) - p * H (S \ N a) ≤ H S)
    (S : Finset α) :
    ∀ U ⊆ S, H U / Q U ≤ H S / Q S := by
  refine S.strongInductionOn ?_
  intro S ih U hUS
  by_cases hUS' : S ⊆ U
  · rw [Finset.Subset.antisymm hUS hUS']
  · have hex : ∃ a ∈ S, a ∉ U := by
      by_contra! hn
      exact hUS' (fun a ha => hn a ha)
    obtain ⟨a,ha,hau⟩ := hex
    let T := S.erase a
    let V := S \ N a
    have ht : T ⊂ S := Finset.erase_ssubset ha
    have hUT : U ⊆ T :=
      fun x hx => Finset.mem_erase.mpr ⟨fun e => hau (e ▸ hx),hUS hx⟩
    have hVT : V ⊆ T := by
      intro x hx
      have hx' := Finset.mem_sdiff.mp hx
      exact Finset.mem_erase.mpr ⟨fun e => hx'.2 (e.symm ▸ hself a),hx'.1⟩
    have hcomp := ih T ht V hVT
    have hbound : H V ≤ (H T / Q T) * Q V := (div_le_iff₀ (hq V)).mp hcomp
    have hstep : H T / Q T ≤ H S / Q S := by
      apply (le_div_iff₀ (hq S)).mpr
      have hqrec : Q S = Q T - p*Q V := hD S a ha
      have hrec : H T - p*H V ≤ H S := hH S a ha
      have hCancel : (H T / Q T) * Q T = H T := div_mul_cancel₀ _ (hq T).ne'
      calc
        (H T / Q T) * Q S = (H T / Q T) * (Q T - p*Q V) := by rw [hqrec]
        _ = H T - p*((H T / Q T)*Q V) := by
          rw [mul_sub, hCancel]
          ring
        _ ≤ H T - p*H V := sub_le_sub_left (mul_le_mul_of_nonneg_left hbound hp) _
        _ ≤ H S := hrec
    exact (ih T ht U hUT).trans hstep

/-- In particular an avoidance function with H(∅) > 0 never vanishes. -/
theorem avoidance_positive {N : α → Finset α} {p : ℝ} {H Q : Finset α → ℝ}
    (hp : 0 ≤ p) (hself : ∀ a, a ∈ N a) (hq : ∀ S, 0 < Q S)
    (hD : Deletion N p Q)
    (hH : ∀ S a, a ∈ S → H (S.erase a) - p * H (S \ N a) ≤ H S)
    (hzero : 0 < H ∅) (S : Finset α) : 0 < H S := by
  have hc := avoidance_ratio_mono hp hself hq hD hH S ∅ (Finset.empty_subset _)
  exact (div_pos_iff_of_pos_right (hq S)).mp ((div_pos hzero (hq ∅)).trans_le hc)

#print axioms clique_delete_eq
#print axioms four_clique_positive
#print axioms avoidance_ratio_mono
#print axioms avoidance_positive

end DensePrime.CliqueLLL
