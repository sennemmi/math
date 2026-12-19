import PairAllocation
import Mathlib.Algebra.BigOperators.Fin

/-! Common C₄ difference: the only material needed for the full blocks is
two compatible same-colour pairs. An extra pair makes parity splitting
unconditional. No probabilistic/cardinality-only permutation shortcuts. -/
namespace Sun34.FourSlots
open Pairs
variable {I A B F :Type*} [Fintype I] [Fintype A] [Fintype B] [Fintype F]

private theorem card_irrel (T:Type*) (f g:Fintype T) :
    @Fintype.card T f = @Fintype.card T g := by
  cases Subsingleton.elim f g
  rfl

theorem enough (t : B→Fin 2) (need : 2*Fintype.card F<Fintype.card B) :
    Fintype.card F≤Fintype.card (PairIx t) := by
  classical
  have hsum : cap t 0+cap t 1=Fintype.card B := by
    have h := Fintype.card_congr (Equiv.sigmaFiberEquiv t)
    simp only [Fintype.card_sigma,Fin.sum_univ_two] at h
    refine Eq.trans ?_ h
    apply congrArg₂ (·+·) <;> exact card_irrel _ _ _
  have eq : Fintype.card (PairIx t)=cap t 0/2+cap t 1/2 := by
    simp only [PairIx,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_two]
  rw [eq]; omega

theorem allocate (outA : A×Fin 2 ↪ I) (outB : B×Fin 2 ↪ I) (marked : F×Fin 2 ↪ A)
    (par : B→Fin 2) (n : Fintype.card A≤Fintype.card B)
    (enoughPairs : Fintype.card F≤Fintype.card (PairIx par)) :
    ∃ (φ : A↪B) (π : Equiv.Perm I), (∀ a k,π (outA (a,k))=outB (φ a,k)) ∧
      ∀ u:F,par (φ (marked (u,0)))=par (φ (marked (u,1))) := by
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le n
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le enoughPairs
  let pre : F×Fin 2 ↪ B := marked.trans g
  let post : F×Fin 2 ↪ B := (f.prodMap (Function.Embedding.refl _)).trans (slot par)
  obtain ⟨rot,hr⟩ := extend_embeddings pre post
  let φ := g.trans rot.toEmbedding
  obtain ⟨π,hπ⟩ := extend_embeddings outA ((φ.prodMap (Function.Embedding.refl _)).trans outB)
  refine ⟨φ,π,fun a k=>hπ (a,k),fun u=>?_⟩
  have h0 : φ (marked (u,0))=slot par (f u,0) := hr (u,0)
  have h1 : φ (marked (u,1))=slot par (f u,1) := hr (u,1)
  rw [h0,h1]
  exact ((enum par (f u).1 (pos (f u).2 0)).property).trans ((enum par (f u).1 (pos (f u).2 1)).property).symm

#print axioms enough
#print axioms allocate
end Sun34.FourSlots