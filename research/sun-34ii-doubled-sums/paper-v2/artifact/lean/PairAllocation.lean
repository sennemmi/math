import TwoShifts
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod

/-! Pair slots of arbitrary finite label blocks. If the row blocks have at
most as many complete pairs as the column blocks, a single global labelled
permutation can send every designated row pair to a full column pair. -/
namespace Sun34.Pairs
open Finset

theorem extend_embeddings {P I : Type*} [Fintype P] [Fintype I] (u v : P ↪ I) :
    ∃ π : Equiv.Perm I, ∀ i, π (u i)=v i := by
  classical
  let R := Set.range u
  let S := Set.range v
  let ea : P ≃ R := Equiv.ofInjective u u.injective
  let eb : P ≃ S := Equiv.ofInjective v v.injective
  let f := ea.symm.trans eb
  let g : {i // i∉R} ≃ {i // i∉S} := Fintype.equivOfCardEq
    (Fintype.card_compl_eq_card_compl (·∈R) (·∈S) (Fintype.card_congr f))
  let π := (Equiv.sumCompl (·∈R)).symm.trans <| (f.sumCongr g).trans (Equiv.sumCompl (·∈S))
  refine ⟨π,fun i => ?_⟩
  have hi : u i∈R := ⟨i,rfl⟩
  simp only [π, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi, Equiv.sumCongr_apply, Sum.map_inl]
  change ((f ⟨u i,hi⟩ : S):I)=v i
  have hx : (⟨u i,hi⟩ : R)=ea i := rfl
  rw [hx]; change (eb (ea.symm (ea i)) : I)=v i
  rw [ea.symm_apply_apply]; rfl

noncomputable section
open scoped Classical
variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

abbrev Fib (s : I→J) (k : J) := {i : I // s i=k}
def cap (s : I→J) (k : J) := Fintype.card (Fib s k)
def enum (s : I→J) (k : J) : Fin (cap s k) ≃ Fib s k := (Fintype.equivFin _).symm
abbrev PairIx (s : I→J) := Σ k, Fin (cap s k / 2)

def pos {n : ℕ} (j : Fin (n/2)) (b : Fin 2) : Fin n :=
  ⟨2*(j:ℕ)+(b:ℕ),by have := j.isLt; have := b.isLt; omega⟩

def slot (s : I→J) : (PairIx s × Fin 2) ↪ I where
  toFun z := ((enum s z.1.1 (pos z.1.2 z.2)):I)
  inj' := by
    rintro ⟨⟨k,j⟩,v⟩ ⟨⟨k',j'⟩,v'⟩ h
    change ((enum s k (pos j v)):I)=((enum s k' (pos j' v')):I) at h
    have ek : k=k' := ((enum s k (pos j v)).property).symm.trans ((congrArg s h).trans (enum s k' (pos j' v')).property)
    subst k'
    have p := (enum s k).injective (Subtype.ext h)
    have ints : 2*(j:ℕ)+(v:ℕ)=2*(j':ℕ)+(v':ℕ) := congrArg Fin.val p
    have ej : j=j' := Fin.ext (by have := v.isLt; have := v'.isLt; omega)
    have ev : v=v' := Fin.ext (by omega)
    subst j'; subst v'; rfl

theorem pair_allocation (s : I→J) (t : I→K)
    (le : Fintype.card (PairIx s) ≤ Fintype.card (PairIx t)) :
    ∃ π : Equiv.Perm I, ∀ d : PairIx s,
      t (π (slot s (d,0)))=t (π (slot s (d,1))) := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let edge : PairIx s × Fin 2 ↪ PairIx t × Fin 2 := f.prodMap (Function.Embedding.refl _)
  let v := edge.trans (slot t)
  obtain ⟨π,hπ⟩ := extend_embeddings (slot s) v
  refine ⟨π,fun d => ?_⟩
  rw [hπ,hπ]
  change t ((enum t (f d).1 (pos (f d).2 0)):I)=t ((enum t (f d).1 (pos (f d).2 1)):I)
  exact (enum t _ _).property.trans (enum t _ _).property.symm

/-- Block-local rearrangements combine into one bijection; no direction is
chosen per block, and no room for a cross-block collision is assumed away. -/
theorem glue (s : I→J) {Z : Type*} (h : I→I→Z) (cross : ∀ i k p q, h i p=h k q → s i=s k)
    (locals : ∀ j, ∃ π : Equiv.Perm (Fib s j),
      Function.Injective fun i : Fib s j => h i (π i)) :
    ∃ π : Equiv.Perm I, Function.Injective fun i => h i (π i) := by
  choose es hes using locals
  let π : Equiv.Perm I := Equiv.ofFiberEquiv es
  refine ⟨π,?_⟩
  intro i k hEq
  have e := cross _ _ _ _ hEq
  let i' : Fib s (s i) := ⟨i,rfl⟩
  let k' : Fib s (s i) := ⟨k,e.symm⟩
  have rep (j : J) (x : Fib s j) : π x=((es j x):I) := by
    obtain ⟨x,hx⟩ := x
    subst j
    rfl
  have ee : h i' (es _ i')=h k' (es _ k') := by simpa only [← rep] using hEq
  exact congrArg Subtype.val (hes _ ee)

#print axioms pair_allocation
#print axioms glue
end
end Sun34.Pairs