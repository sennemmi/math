import Mathlib.Tactic

/-! Finite-measure, rational arithmetic version of the symmetric lopsided
local lemma. No probability library, independence assumptions, or exponential
inequalities. "good S" is the mass avoiding S, "hit i S" the mass of event i
among these outcomes. -/
namespace MPBypass
namespace Lopsided
open scoped BigOperators
variable {I : Type*} [DecidableEq I]

private theorem cover (g : Finset I → ℚ) (h : I → Finset I → ℚ)
    (step : ∀ i S, i ∉ S → g (insert i S) + h i S = g S)
    (anti : ∀ i {S T : Finset I}, S ⊆ T → h i T ≤ h i S)
    (S J : Finset I) (dis : Disjoint S J) :
    g S ≤ g (S ∪ J) + ∑ j ∈ J, h j S := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    have hdis : Disjoint S J := Finset.disjoint_left.mpr (by
      intro z hz hzJ
      exact Finset.disjoint_left.mp dis hz (Finset.mem_insert_of_mem hzJ))
    have hjS : j ∉ S := fun hz => Finset.disjoint_left.mp dis hz (Finset.mem_insert_self ..)
    have hstep := step j (S ∪ J) (by simp [hjS,hj])
    have hanti := anti j (Finset.subset_union_left (s₁:=S) (s₂:=J))
    have hprev := ih hdis
    have he : S ∪ insert j J = insert j (S ∪ J) := by ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [he,Finset.sum_insert hj]
    linarith

/-- Lopsided local lemma with parameter p and the elementary criterion 4*p*D<=1.
This works for arbitrary event weights satisfying the usual finite measure laws. -/
theorem condition_bound (g : Finset I → ℚ) (h : I → Finset I → ℚ)
    (N : I → Finset I) (p : ℚ)
    (hp : 0 ≤ p) (g0 : ∀ S, 0 ≤ g S)
    (step : ∀ i S, i ∉ S → g (insert i S) + h i S = g S)
    (anti : ∀ i {S T : Finset I}, S ⊆ T → h i T ≤ h i S)
    (neg : ∀ i S, i ∉ S → Disjoint S (N i) → h i S ≤ p*g S)
    (deg : ∀ i, 4*p*((N i).card:ℚ) ≤ 1)
    (S : Finset I) : ∀ i ∉ S, h i S ≤ 2*p*g S := by
  intro i hi
  induction S using Finset.strongInductionOn generalizing i with
  | _ S IH =>
    let T := S \ N i
    let J := S ∩ N i
    have hTS : T ⊆ S := Finset.sdiff_subset
    have hTN : Disjoint T (N i) := by
      apply Finset.disjoint_left.mpr
      intro x hx
      exact (Finset.mem_sdiff.mp hx).2
    have hiT : i ∉ T := fun h => hi (hTS h)
    have hn := neg i T hiT hTN
    by_cases e : T = S
    · rw [e] at hn
      nlinarith [mul_nonneg hp (g0 S)]
    · have ht : T ⊂ S := (Finset.ssubset_iff_subset_ne).mpr ⟨hTS,e⟩
      have hTJ : Disjoint T J := by
        apply Finset.disjoint_left.mpr
        intro x hx hj
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hj).2
      have hun : T ∪ J = S := by
        ext x
        simp only [T,J,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
        tauto
      have hcov := cover g h step anti T J hTJ
      rw [hun] at hcov
      have hsum : (∑ j ∈ J, h j T) ≤ ∑ _j ∈ J, 2*p*g T := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact IH T ht j (fun h => Finset.disjoint_left.mp hTJ h hj)
      have hsum' : (∑ j ∈ J, h j T) ≤ (J.card:ℚ)*(2*p*g T) := by simpa using hsum
      have hsize : (J.card:ℚ) ≤ ((N i).card:ℚ) := by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁:=S) (s₂:=N i))
      have hd : 4*p*(J.card:ℚ) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hsize (by positivity)) (deg i)
      have hsplit : g T ≤ 2*g S := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hd) (g0 T)]
      have hanti := anti i hTS
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hsplit)]

theorem avoid_positive (g : Finset I → ℚ) (h : I → Finset I → ℚ)
    (N : I → Finset I) (p : ℚ)
    (hp : 0 ≤ p) (hp' : 2*p < 1) (g0 : ∀ S, 0 ≤ g S) (gt : 0 < g ∅)
    (step : ∀ i S, i ∉ S → g (insert i S) + h i S = g S)
    (anti : ∀ i {S T : Finset I}, S ⊆ T → h i T ≤ h i S)
    (neg : ∀ i S, i ∉ S → Disjoint S (N i) → h i S ≤ p*g S)
    (deg : ∀ i, 4*p*((N i).card:ℚ) ≤ 1) (S : Finset I) : 0 < g S := by
  induction S using Finset.induction_on with
  | empty => exact gt
  | @insert i S hi ih =>
    have hc := condition_bound g h N p hp g0 step anti neg deg S i hi
    have hs := step i S hi
    nlinarith [mul_pos (sub_pos.mpr hp') ih]

#print axioms condition_bound
#print axioms avoid_positive
end Lopsided
end MPBypass

/-! A concrete counting interpretation of the rational-mass theorem. -/
namespace MPBypass.Lopsided
variable {I Ω : Type*} [DecidableEq I] [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- All finite outcomes in which no event indexed by S takes place. -/
noncomputable def avoiding (events : I → Finset Ω) (S : Finset I) : Finset Ω := by
  classical
  exact Finset.univ.filter fun w => ∀ i ∈ S, w ∉ events i

omit [DecidableEq I] [Nonempty Ω] in
private theorem avoiding_subset (ev : I → Finset Ω) {S T : Finset I} (s : S ⊆ T) :
    avoiding ev T ⊆ avoiding ev S := by
  classical
  intro w hw
  simp only [avoiding, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact fun i hi => hw i (s hi)

/-- If true events lose measure after conditioning on nonneighbors, and each has
at most 1/(4p) neighbors, some outcome avoids all the requested events. -/
theorem finite_avoid (ev : I → Finset Ω) (N : I → Finset I) (p : ℚ)
    (hp : 0 ≤ p) (small : 2*p < 1)
    (neg : ∀ i S, i ∉ S → Disjoint S (N i) →
      (((avoiding ev S ∩ ev i).card:ℕ):ℚ) ≤ p * ((avoiding ev S).card:ℚ))
    (deg : ∀ i, 4*p*((N i).card:ℚ) ≤ 1)
    (S : Finset I) : ∃ w : Ω, ∀ i ∈ S, w ∉ ev i := by
  classical
  let g (T : Finset I) : ℚ := ((avoiding ev T).card:ℚ)
  let h (i : I) (T : Finset I) : ℚ := ((avoiding ev T ∩ ev i).card:ℚ)
  have hg : ∀ T, 0 ≤ g T := fun T => Nat.cast_nonneg (α:=ℚ) _
  have hg0 : 0 < g ∅ := by simpa [g, avoiding] using (Fintype.card_pos (α:=Ω))
  have hstep : ∀ i T, i ∉ T → g (insert i T) + h i T = g T := by
    intro i T hi
    have he : avoiding ev (insert i T) = avoiding ev T \ ev i := by
      ext w
      simp only [avoiding,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,
        Finset.forall_mem_insert]
      tauto
    dsimp only [g,h]
    rw [he]
    exact_mod_cast Finset.card_sdiff_add_card_inter (avoiding ev T) (ev i)
  have hanti : ∀ i {T U : Finset I}, T ⊆ U → h i U ≤ h i T := by
    intro i T U hTU
    dsimp only [h]
    have hh : (avoiding ev U ∩ ev i) ⊆ (avoiding ev T ∩ ev i) := Finset.inter_subset_inter_right (avoiding_subset ev hTU)
    exact_mod_cast Finset.card_le_card hh
  have hx := avoid_positive g h N p hp small hg hg0 hstep hanti neg deg S
  dsimp only [g] at hx
  have hn : 0 < (avoiding ev S).card := by exact_mod_cast hx
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hn
  refine ⟨w, ?_⟩
  simpa [avoiding] using hw

#print axioms finite_avoid
end MPBypass.Lopsided
