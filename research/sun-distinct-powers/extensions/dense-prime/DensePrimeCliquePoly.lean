import DensePrimeCliqueLLL
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The actual independent-set polynomial and the finite counting conclusion
of the four-clique lemma. The lopsided counting inequality remains an
explicit input, to be proved separately for each sample space. -/
namespace DensePrime.CliquePoly

open scoped BigOperators
open DensePrime.CliqueLLL

variable {α : Type*} [DecidableEq α]

def Independent (N : α → Finset α) (I : Finset α) : Prop :=
  ∀ ⦃a b : α⦄, a ∈ I → b ∈ I → a ≠ b → a ∉ N b

noncomputable def family (N : α → Finset α) (S : Finset α) : Finset (Finset α) := by
  classical
  exact S.powerset.filter (Independent N)

theorem mem_family {N : α → Finset α} {I S : Finset α} :
    I ∈ family N S ↔ I ⊆ S ∧ Independent N I := by
  classical
  simp [family]

noncomputable def poly (N : α → Finset α) (p : ℝ) (S : Finset α) : ℝ :=
  ∑ I ∈ family N S, (-p)^I.card

@[simp] theorem poly_empty (N : α → Finset α) (p : ℝ) : poly N p ∅ = 1 := by
  classical
  have h : family N ∅ = {∅} := by
    ext I
    rw [mem_family,Finset.mem_singleton]
    constructor
    · exact fun h => Finset.Subset.antisymm h.1 (Finset.empty_subset _)
    · rintro rfl
      exact ⟨fun _ hx => hx, by intro a b ha; simp at ha⟩
  simp [poly,h]

private theorem independent_insert {N : α → Finset α}
    (hsym : ∀ a b, a ∈ N b ↔ b ∈ N a)
    {I : Finset α} {e : α} (hI : Independent N I)
    (hfree : ∀ x ∈ I, x ∉ N e) : Independent N (insert e I) := by
  intro a b ha hb hab
  rcases Finset.mem_insert.mp ha with ha | ha
  · subst a
    rcases Finset.mem_insert.mp hb with hb | hb
    · exact (hab hb.symm).elim
    · exact fun h => hfree b hb ((hsym _ _).mp h)
  · rcases Finset.mem_insert.mp hb with hb | hb
    · subst b
      exact hfree a ha
    · exact hI ha hb hab

private theorem family_filter_absent (N : α → Finset α) (S : Finset α) (e : α) :
    (family N S).filter (fun I => e ∉ I) = family N (S.erase e) := by
  ext I
  rw [Finset.mem_filter,mem_family,mem_family]
  constructor
  · rintro ⟨⟨hsub,hI⟩,hno⟩
    refine ⟨?_, hI⟩
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun he => hno (he ▸ hx),hsub hx⟩
  · rintro ⟨hsub,hI⟩
    refine ⟨⟨fun x hx => (Finset.mem_erase.mp (hsub hx)).2,hI⟩,?_⟩
    intro he
    exact (Finset.mem_erase.mp (hsub he)).1 rfl

private theorem absent_of_family_sdiff {N : α → Finset α} (hself : ∀ a, a ∈ N a)
    {S I : Finset α} {e : α} (h : I ∈ family N (S \ N e)) : e ∉ I :=
  fun he => (Finset.mem_sdiff.mp ((mem_family.mp h).1 he)).2 (hself e)

private theorem family_filter_present (N : α → Finset α)
    (hself : ∀ a, a ∈ N a) (hsym : ∀ a b, a ∈ N b ↔ b ∈ N a)
    (S : Finset α) (e : α) (he : e ∈ S) :
    (family N S).filter (fun I => e ∈ I) = (family N (S \ N e)).image (insert e) := by
  ext I
  rw [Finset.mem_filter,mem_family,Finset.mem_image]
  constructor
  · rintro ⟨⟨hsub,hI⟩,heI⟩
    refine ⟨I.erase e, mem_family.mpr ⟨?_,?_⟩, Finset.insert_erase heI⟩
    · intro x hx
      obtain ⟨hne,hxi⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_sdiff.mpr ⟨hsub hxi,hI hxi heI hne⟩
    · intro a b ha hb hne
      exact hI (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp hb).2 hne
  · rintro ⟨J,hJ,rfl⟩
    obtain ⟨hsub,hind⟩ := mem_family.mp hJ
    have hfree : ∀ x ∈ J, x ∉ N e :=
      fun _ hx => (Finset.mem_sdiff.mp (hsub hx)).2
    refine ⟨⟨?_,independent_insert hsym hind hfree⟩,by simp⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact he
    · exact (Finset.mem_sdiff.mp (hsub hx)).1

/-- Partition independent sets according to whether they contain e. -/
theorem poly_deletion (N : α → Finset α) (p : ℝ)
    (hself : ∀ a, a ∈ N a) (hsym : ∀ a b, a ∈ N b ↔ b ∈ N a) :
    Deletion N p (poly N p) := by
  classical
  intro S e he
  have hinj : ∀ ⦃I : Finset α⦄, I ∈ family N (S \ N e) →
      ∀ ⦃J : Finset α⦄, J ∈ family N (S \ N e) →
        insert e I = insert e J → I = J := by
    intro I hI J hJ eq
    have h₁ := absent_of_family_sdiff hself hI
    have h₂ := absent_of_family_sdiff hself hJ
    ext x
    by_cases hx : x = e
    · subst x
      simp [h₁,h₂]
    · have hh : (x ∈ insert e I) ↔ x ∈ insert e J := by rw [eq]
      simpa [Finset.mem_insert,hx] using hh
  have hs := Finset.sum_filter_add_sum_filter_not (family N S)
    (fun I => e ∈ I) (fun I => (-p)^I.card)
  rw [family_filter_present N hself hsym S e he,family_filter_absent N S e] at hs
  have hweight :
      (∑ I ∈ (family N (S \ N e)).image (insert e), (-p)^I.card) =
        (-p) * poly N p (S \ N e) := by
    rw [Finset.sum_image hinj]
    unfold poly
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro I hI
    rw [Finset.card_insert_of_notMem (absent_of_family_sdiff hself hI),pow_succ,mul_comm]
  rw [hweight] at hs
  change (-p) * poly N p (S \ N e) + poly N p (S.erase e) = poly N p S at hs
  linarith only [hs]

section FiniteAvoidance

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

noncomputable def avoiding (E : α → Finset Ω) (S : Finset α) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun x => ∀ a ∈ S, x ∉ E a)

theorem mem_avoiding {E : α → Finset Ω} {S : Finset α} {x : Ω} :
    x ∈ avoiding E S ↔ ∀ a ∈ S, x ∉ E a := by
  classical
  simp [avoiding]

private theorem avoiding_erase_sdiff {E : α → Finset Ω}
    {S : Finset α} {a : α} (ha : a ∈ S) :
    avoiding E S = avoiding E (S.erase a) \ E a := by
  ext x
  rw [mem_avoiding,Finset.mem_sdiff,mem_avoiding]
  constructor
  · intro h
    exact ⟨fun b hb => h b (Finset.mem_erase.mp hb).2,h a ha⟩
  · rintro ⟨h,h₀⟩ b hb
    by_cases he : b=a
    · subst b
      exact h₀
    · exact h b (Finset.mem_erase.mpr ⟨he,hb⟩)

/-- The lopsided counting hypothesis on disjoint neighbourhoods supplies
the one-vertex avoidance inequality with no independence assumption. -/
theorem avoiding_count_step {N : α → Finset α} {p : ℝ} {E : α → Finset Ω}
    (hself : ∀ a, a ∈ N a)
    (hLop : ∀ a V, Disjoint V (N a) →
      ((avoiding E V ∩ E a).card : ℝ) ≤ p * ((avoiding E V).card : ℝ))
    (S : Finset α) (a : α) (ha : a ∈ S) :
    ((avoiding E (S.erase a)).card : ℝ) -
        p*((avoiding E (S \ N a)).card : ℝ) ≤ ((avoiding E S).card : ℝ) := by
  let U := avoiding E (S.erase a)
  let V := S \ N a
  have hsub : U ∩ E a ⊆ avoiding E V ∩ E a := by
    intro x hx
    obtain ⟨hu,he⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_inter.mpr ⟨mem_avoiding.mpr ?_,he⟩
    intro b hb
    obtain ⟨hbS,hbn⟩ := Finset.mem_sdiff.mp hb
    have hne : b ≠ a := fun e => hbn (e.symm ▸ hself a)
    exact mem_avoiding.mp hu b (Finset.mem_erase.mpr ⟨hne,hbS⟩)
  have hdis : Disjoint V (N a) := Finset.disjoint_left.mpr
    (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 h₂)
  have hsmall : ((U ∩ E a).card : ℝ) ≤ ((avoiding E V ∩ E a).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hbig := hsmall.trans (hLop a V hdis)
  have hsum : ((U \ E a).card : ℝ) + ((U ∩ E a).card : ℝ) = (U.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_inter U (E a)
  rw [avoiding_erase_sdiff ha]
  change (U.card : ℝ) - p*((avoiding E V).card : ℝ) ≤ ((U \ E a).card : ℝ)
  linarith only [hbig,hsum]

/-- Finite four-clique avoidance, with the actual independence polynomial
constructed internally. Applications supply the lopsided count comparison. -/
theorem four_clique_exists [Nonempty Ω] {N L₁ L₂ L₃ L₄ : α → Finset α}
    {p μ : ℝ} {R C : ℕ} (E : α → Finset Ω)
    (hp : 0 ≤ p) (hμ : 0 ≤ μ)
    (hself : ∀ a, a ∈ N a) (hsym : ∀ a b, a ∈ N b ↔ b ∈ N a)
    (hcover : ∀ a, N a = ((L₁ a ∪ L₂ a) ∪ L₃ a) ∪ L₄ a)
    (hc₁ : ∀ a, IsClique N (L₁ a)) (hc₂ : ∀ a, IsClique N (L₂ a))
    (hc₃ : ∀ a, IsClique N (L₃ a)) (hc₄ : ∀ a, IsClique N (L₄ a))
    (hk₁ : ∀ a, (L₁ a).card ≤ R) (hk₂ : ∀ a, (L₂ a).card ≤ R)
    (hk₃ : ∀ a, (L₃ a).card ≤ C) (hk₄ : ∀ a, (L₄ a).card ≤ C)
    (hbudget : p * (1 + μ) * (1 + (R : ℝ) * μ)^2 * (1 + (C : ℝ) * μ)^2 ≤ μ)
    (hLop : ∀ a V, Disjoint V (N a) →
      ((avoiding E V ∩ E a).card : ℝ) ≤ p * ((avoiding E V).card : ℝ))
    (S : Finset α) : ∃ x : Ω, ∀ a ∈ S, x ∉ E a := by
  have hD := poly_deletion N p hself hsym
  have hq (T : Finset α) : 0 < poly N p T :=
    (four_clique_positive hp hμ hself hcover hc₁ hc₂ hc₃ hc₄ hk₁ hk₂ hk₃ hk₄
      hbudget (by rw [poly_empty]; exact zero_lt_one) hD T).1
  let H : Finset α → ℝ := fun T => ((avoiding E T).card : ℝ)
  have hzero : 0 < H ∅ := by
    have h : 0 < (avoiding E (∅ : Finset α)).card := Finset.card_pos.mpr ⟨
      Classical.choice inferInstance, mem_avoiding.mpr (by intro a ha; simp at ha)⟩
    change 0 < ((avoiding E (∅ : Finset α)).card : ℝ)
    exact_mod_cast h
  have hpos : 0 < H S :=
    avoidance_positive hp hself hq hD (avoiding_count_step hself hLop) hzero S
  change 0 < ((avoiding E S).card : ℝ) at hpos
  have hpos' : 0 < (avoiding E S).card := by exact_mod_cast hpos
  obtain ⟨x,hx⟩ := Finset.card_pos.mp hpos'
  exact ⟨x,mem_avoiding.mp hx⟩

end FiniteAvoidance

#print axioms poly_deletion
#print axioms avoiding_count_step
#print axioms four_clique_exists

end DensePrime.CliquePoly
