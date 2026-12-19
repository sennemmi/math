import DensePrimeCliquePermutations
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A collision-uniqueness criterion for an actual finite normal board. -/
namespace DensePrime.FewCollisions

open DensePrime.CliqueBoard DensePrime.CliquePermutations DensePrime.CliqueLLL DensePrime.CliquePoly
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

def UniqueOnColumns (q : ι → ι → Γ) : Prop :=
   ∀ u v i j s t, u≠v → q i u=q j v → q s u=q t v → i=s ∧ j=t

private def columns {q : ι → ι → Γ} (e : Collision q) : ι×ι := e.val.2

private theorem columns_inj {q : ι → ι → Γ} (h : UniqueOnColumns q) :
    Function.Injective (columns (q:=q)) := by
  intro e f he
  -- Keeping the subtype values together makes the proof independent of their witnesses.
  have c₁ := congrArg Prod.fst he
  have c₂ := congrArg Prod.snd he
  change e.val.2.1=f.val.2.1 at c₁
  change e.val.2.2=f.val.2.2 at c₂
  apply Subtype.ext
  apply Prod.ext _ he
  have hh := h e.val.2.1 e.val.2.2 e.val.1.1 e.val.1.2 f.val.1.1 f.val.1.2
    e.property.2.1 e.property.2.2
    (by rw [c₁,c₂]; exact f.property.2.2)
  exact Prod.ext hh.1 hh.2

/-- The reverse orientation of any actual collision is absent from the
injective column image, since the event convention orders rows. -/
theorem card_strict {q : ι → ι → Γ} (hu : UniqueOnColumns q) (a : Collision q) :
    Fintype.card (Collision q) < Fintype.card ι * (Fintype.card ι-1) := by
  classical
  let B := (Finset.univ : Finset ι).offDiag
  let A := (Finset.univ : Finset (Collision q)).image columns
  have hs : A ⊆ B := by
    intro u hu
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hu
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,e.property.2.1⟩
  let w := (a.val.2.2,a.val.2.1)
  have hw : w∈B := Finset.mem_offDiag.mpr
    ⟨Finset.mem_univ _,Finset.mem_univ _,Ne.symm a.property.2.1⟩
  have hwn : w∉A := by
    intro h
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp h
    have h₁ := congrArg Prod.fst he
    have h₂ := congrArg Prod.snd he
    have hh := hu a.val.2.2 a.val.2.1 e.val.1.1 e.val.1.2 a.val.1.2 a.val.1.1
      (Ne.symm a.property.2.1)
      (by change e.val.2.1=a.val.2.2 at h₁
          change e.val.2.2=a.val.2.1 at h₂
          rw [← h₁,← h₂]; exact e.property.2.2)
      a.property.2.2.symm
    exact (not_lt_of_ge (le_of_lt a.property.1)) (by simpa only [hh.1,hh.2] using e.property.1)
  have hstrict : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
    ⟨hs,fun h => hwn (h.symm ▸ hw)⟩
  have hcard := Finset.card_lt_card hstrict
  simpa [A,B,Finset.card_image_of_injective _ (columns_inj hu),Nat.mul_sub] using hcard

theorem rainbow {q : ι → ι → Γ} (hu : UniqueOnColumns q) :
    ∃ σ : Equiv.Perm ι, Function.Injective (fun i => q i (σ i)) := by
  classical
  let E : Collision q → Finset (Equiv.Perm ι) := sampleEvents event
  let B := (Finset.univ : Finset (Collision q)).biUnion E
  have hav : avoiding E (∅ : Finset (Collision q)) = Finset.univ := by
    ext σ
    simp [mem_avoiding]
  have exists_good : ∃ σ : Equiv.Perm ι, σ∉B := by
    by_cases h : Nonempty (Collision q)
    · obtain ⟨a⟩ := h
      let N : Nat := Fintype.card ι * (Fintype.card ι-1)
      let M : Nat := Fintype.card (Equiv.Perm ι)
      have hN := card_strict hu a
      have hn : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
      have hm : 0<(M:ℝ) := by
        letI : Nonempty (Equiv.Perm ι) := ⟨Equiv.refl ι⟩
        exact_mod_cast (Fintype.card_pos : 0<Fintype.card (Equiv.Perm ι))
      have hE (e : Collision q) : ((E e).card : ℝ) ≤ (1/(N:ℝ))*(M:ℝ) := by
        have H := permutation_lopsided (event (q:=q)) e ∅ (by simp)
        change ((avoiding E ∅ ∩ E e).card : ℝ) ≤ (1/(N:ℝ))*((avoiding E ∅).card : ℝ) at H
        simpa [hav,M] using H
      have hB : ((B.card : Nat) : ℝ) ≤
          ∑ e : Collision q, ((E e).card : ℝ) := by
        exact_mod_cast (Finset.card_biUnion_le :
          B.card ≤ ∑ e : Collision q, (E e).card)
      have hn' : (Fintype.card (Collision q) : ℝ)<N := by exact_mod_cast hN
      have hh : ((B.card : Nat) : ℝ)<M := by
        refine lt_of_le_of_lt (hB.trans (Finset.sum_le_sum (fun e _ => hE e))) ?_
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        have ht := mul_lt_mul_of_pos_right hn' (mul_pos (one_div_pos.mpr hn) hm)
        exact ht.trans_eq (by field_simp [ne_of_gt hn])
      have ht : B.card<(Finset.univ : Finset (Equiv.Perm ι)).card := by
        rw [Finset.card_univ]
        exact_mod_cast hh
      by_contra! hbad
      exact (not_lt_of_ge (Finset.card_le_card (fun e _ => hbad e))) ht
    · refine ⟨Equiv.refl ι,?_⟩
      intro he
      obtain ⟨e,_,_⟩ := Finset.mem_biUnion.mp he
      exact h ⟨e⟩
  obtain ⟨σ,hσ⟩ := exists_good
  refine ⟨σ,?_⟩
  intro i j hc
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · let a : Collision q := ⟨((i,j),(σ i,σ j)),h,fun e => hn (σ.injective e),hc⟩
    exact hσ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,mem_samples.mpr ⟨rfl,rfl⟩⟩)
  · let a : Collision q := ⟨((j,i),(σ j,σ i)),h,fun e => hn (σ.injective e.symm),hc.symm⟩
    exact hσ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,mem_samples.mpr ⟨rfl,rfl⟩⟩)

#print axioms card_strict
#print axioms rainbow

end DensePrime.FewCollisions
