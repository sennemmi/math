import InfiniteOrderComplete
import CharZeroModule

namespace SunDistinctPowers.InfiniteGlobal
open InfiniteOrderComplete

/-- Arbitrarily many infinite-order commensurability classes, each using
its inherited positive exponents. No contiguity assumption is needed. -/
theorem all_infinite_matching {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G) (ha : Function.Injective a) (hinf : ∀ i, orderOf (a i)=0)
    (w : Fin n → ℕ) (hw : StrictMono w) (hpos : ∀ i, 0<w i) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => (a (σ i))^(w i)) := by
  classical
  let S : Setoid (Fin n) :=
    ⟨fun i j => Commensurable (a i) (a j),
     ⟨fun i => commensurable_refl (a i),
      fun h => commensurable_symm h, fun h k => commensurable_trans h k⟩⟩
  let key := Quotient.mk S
  let out := fun i j => (a j)^(w i)
  apply CharZeroModule.assemble_key_matching key out
  · intro i j i' j' hj hj' hh
    have h : Commensurable (a j) (a j') := by
      refine ⟨w i',w i,by exact_mod_cast (hpos i').ne',by exact_mod_cast (hpos i).ne',?_⟩
      simpa only [zpow_natCast] using hh
    exact hj.symm.trans ((Quotient.sound h).trans hj')
  · intro k
    let F := {i : Fin n // key i=k}
    let d := Fintype.card F
    let φ : Fin d ≃ F := (Fintype.equivFin F).symm
    obtain ⟨π,hπ⟩ := RealMatching.monotone_permutation (fun i : Fin d => w (φ i).val)
    let ψ : Fin d ≃ F := π.trans φ
    let W := fun i : Fin d => w (ψ i).val
    let A := fun i : Fin d => a (ψ i).val
    have hW : StrictMono W := by
      intro i j hij
      apply lt_of_le_of_ne (hπ hij.le)
      intro he
      exact (ne_of_lt hij) (ψ.injective (Subtype.ext (hw.injective he)))
    have hcomm (i j : Fin d) (_ : i≠j) : Commensurable (A i) (A j) :=
      Quotient.exact ((ψ i).property.trans (ψ j).property.symm)
    obtain ⟨σ,hσ⟩ := infinite_class_distinct_powers A
      (ha.comp (Subtype.val_injective.comp ψ.injective)) (fun i => hinf (ψ i).val)
      hcomm W hW (fun i => hpos (ψ i).val)
    refine ⟨ψ.symm.trans (σ.trans ψ),?_⟩
    intro i j hh
    apply ψ.symm.injective
    apply hσ
    simpa [A,W,out] using hh

#print axioms all_infinite_matching
end SunDistinctPowers.InfiniteGlobal
