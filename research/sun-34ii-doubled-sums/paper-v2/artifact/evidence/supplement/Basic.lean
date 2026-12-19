import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-! Finite-set and labelled versions of Sun's two-direction matching problem. -/
namespace Sun34
universe u
variable {G : Type u} [AddCommGroup G]

def value (reverse : Bool) (a b : G) : G :=
  if reverse then a + a + b else a + (b + b)

def Matches {I : Type*} (a b : I → G) (s : Bool) : Prop :=
  ∃ σ : Equiv.Perm I, Function.Injective fun i => value s (a i) (b (σ i))

def EitherMatch {I : Type*} (a b : I → G) : Prop :=
  Matches a b false ∨ Matches a b true

def SetMatch (A B : Finset G) : Prop :=
  ∃ e : (↑A : Type u) ≃ (↑B : Type u),
    (Function.Injective fun a : (↑A : Type u) => value false (a : G) (e a : G)) ∨
    (Function.Injective fun a : (↑A : Type u) => value true (a : G) (e a : G))

theorem recoverSets {n : ℕ}
    (h : ∀ (a b : Fin n → G), Function.Injective a → Function.Injective b → EitherMatch a b)
    (A B : Finset G) (hA : A.card = n) (hB : B.card = n) : SetMatch A B := by
  classical
  let e : Fin n ≃ (↑A : Type u) := (Fintype.equivFinOfCardEq (by simpa using hA)).symm
  let f : Fin n ≃ (↑B : Type u) := (Fintype.equivFinOfCardEq (by simpa using hB)).symm
  have go (s : Bool) (σ : Equiv.Perm (Fin n))
      (hi : Function.Injective fun i => value s (e i : G) (f (σ i) : G)) :
      Function.Injective fun i : (↑A : Type u) =>
        value s (i : G) ((e.symm.trans (σ.trans f)) i : G) := by
    intro i j hij
    apply e.symm.injective
    apply hi
    simpa using hij
  rcases h (fun i => (e i : G)) (fun i => (f i : G))
      (Subtype.val_injective.comp e.injective) (Subtype.val_injective.comp f.injective) with h₀ | h₁
  · obtain ⟨σ, hi⟩ := h₀
    exact ⟨e.symm.trans (σ.trans f), Or.inl (go false σ hi)⟩
  · obtain ⟨σ, hi⟩ := h₁
    exact ⟨e.symm.trans (σ.trans f), Or.inr (go true σ hi)⟩

#print axioms recoverSets
end Sun34
