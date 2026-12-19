import C34RainbowMatching
import Basic
namespace MPBypass.Rainbow
open Finset MPBypass.Lopsided MPBypass.PermutationCoupling
variable {A G : Type*} [Fintype A] [LinearOrder A]
noncomputable section
open scoped Classical

theorem card_N_split {c : Cell A→G} {R C : ℕ}
    (br : ∀ i, (incident c (.inl i)).card≤R) (bc : ∀ j, (incident c (.inr j)).card≤C)
    (e : Bad c) : (N e).card ≤ 2*(R+C) := by
  let ir (i : A) := incident c (.inl i)
  let ic (j : A) := incident c (.inr j)
  have he : N e=ir e.1.1.1 ∪ (ir e.1.2.1 ∪ (ic e.1.1.2 ∪ ic e.1.2.2)) := by
    ext z
    simp [N,lines,ir,ic]
  rw [he]
  have h1 := card_union_le (ir e.1.1.1) (ir e.1.2.1 ∪ (ic e.1.1.2 ∪ ic e.1.2.2))
  have h2 := card_union_le (ir e.1.2.1) (ic e.1.1.2 ∪ ic e.1.2.2)
  have h3 := card_union_le (ic e.1.1.2) (ic e.1.2.2)
  have b1 : (ir e.1.1.1).card≤R := br _
  have b2 : (ir e.1.2.1).card≤R := br _
  have b3 : (ic e.1.1.2).card≤C := bc _
  have b4 : (ic e.1.2.2).card≤C := bc _
  omega

/-- General colouring with possibly repeated labels in rows. -/
theorem matching_by_incidence {c : Cell A→G} {R C : ℕ}
    (m3 : 3≤Fintype.card A) (br : ∀ i, (incident c (.inl i)).card≤R)
    (bc : ∀ j, (incident c (.inr j)).card≤C)
    (small : 8*(R+C)≤Fintype.card A*(Fintype.card A-1)) :
    ∃ σ : Equiv.Perm A, Function.Injective (fun i=>c (i,σ i)) := by
  let B := Fintype.card A*(Fintype.card A-1)
  have hB : 2<B := by
    dsimp [B]
    calc
      _ < 3*2 := by decide
      _ ≤ _ := Nat.mul_le_mul m3 (by omega)
  have bpos : (0:ℚ)<B := by exact_mod_cast (by omega : 0<B)
  have hsmall : 2*(1/(B:ℚ))<1 := by
    rw [mul_one_div,div_lt_one bpos]
    exact_mod_cast hB
  obtain ⟨σ,hσ⟩ := finite_avoid event N (1/(B:ℚ)) (by positivity) hsmall
    (fun e s _ hD=> by
      rw [one_div_mul_eq_div,le_div_iff₀ bpos]
      exact_mod_cast count_negative hD)
    (fun e=>by
      have hn := card_N_split br bc e
      have ht : 4*(N e).card≤B := by dsimp [B]; omega
      rw [mul_one_div,div_mul_eq_mul_div,div_le_one bpos]
      exact_mod_cast ht)
    (univ : Finset (Bad c))
  refine ⟨σ,?_⟩
  intro i j eq
  by_contra he
  obtain e|e := lt_or_gt_of_ne he
  · let bad : Bad c := ⟨((i,σ i),(j,σ j)),e,fun hij => he (σ.injective hij),eq⟩
    exact hσ bad (mem_univ _) (by simp [event,bad])
  · let bad : Bad c := ⟨((j,σ j),(i,σ i)),e,fun hij => he (σ.injective hij.symm),eq.symm⟩
    exact hσ bad (mem_univ _) (by simp [event,bad])

#print axioms matching_by_incidence
end
end MPBypass.Rainbow