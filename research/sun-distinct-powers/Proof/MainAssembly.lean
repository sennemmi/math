import Mathlib.Logic.Equiv.Fin.Basic
import InfiniteGlobal
import AsymptoticSun

namespace SunDistinctPowers.MainAssembly

/-- Concatenate two independently matched families on disjoint positive-power
supports. The second side uses the original exponents shifted by m. -/
theorem concatenate_matches {G : Type*} [Group G] {m k : ℕ}
    (a : Fin m → G) (b : Fin k → G)
    (hsep : ∀ i j (p q : ℕ), 0<p → 0<q → (a i)^p ≠ (b j)^q)
    (σ : Equiv.Perm (Fin m)) (ha : Function.Injective (fun i => (a (σ i))^(i.val+1)))
    (τ : Equiv.Perm (Fin k)) (hb : Function.Injective (fun i => (b (τ i))^(m+i.val+1))) :
    ∃ π : Equiv.Perm (Fin (m+k)), Function.Injective
      (fun i => (Sum.elim a b (finSumFinEquiv.symm (π i)))^(i.val+1)) := by
  let F : Fin m ⊕ Fin k ≃ Fin (m+k) := finSumFinEquiv
  let π : Equiv.Perm (Fin (m+k)) := F.symm.trans ((Equiv.sumCongr σ τ).trans F)
  have hL (i : Fin m) : (Sum.elim a b (F.symm (π (F (.inl i)))))^((F (.inl i)).val+1) =
      (a (σ i))^(i.val+1) := by simp [π,F,finSumFinEquiv_apply_left]
  have hR (i : Fin k) : (Sum.elim a b (F.symm (π (F (.inr i)))))^((F (.inr i)).val+1) =
      (b (τ i))^(m+i.val+1) := by simp [π,F,finSumFinEquiv_apply_right]
  refine ⟨π,?_⟩
  intro i j h
  obtain ⟨l,rfl⟩ := F.surjective i
  obtain ⟨r,rfl⟩ := F.surjective j
  change (Sum.elim a b (F.symm (π (F l))))^((F l).val+1) =
    (Sum.elim a b (F.symm (π (F r))))^((F r).val+1) at h
  rcases l with l|l <;> rcases r with r|r
  · rw [hL,hL] at h
    rw [ha h]
  · rw [hL,hR] at h
    exact (hsep (σ l) (τ r) _ _ (by omega) (by omega) h).elim
  · rw [hR,hL] at h
    exact (hsep (σ r) (τ l) _ _ (by omega) (by omega) h.symm).elim
  · rw [hR,hR] at h
    rw [hb h]

#print axioms concatenate_matches
end SunDistinctPowers.MainAssembly

namespace SunDistinctPowers.MainAssembly

/-- A positive power of an infinite-order element never equals a
power of a finite-order element. -/
theorem finite_infinite_separate {G : Type*} [Group G] {a b : G}
    (ha : IsOfFinOrder a) (hb : orderOf b=0) {p q : ℕ} (hq : 0<q) :
    a^p ≠ b^q := by
  intro h
  have hf : IsOfFinOrder (a^p) := ha.pow
  rw [h,isOfFinOrder_pow] at hf
  exact hf.elim (orderOf_eq_zero_iff.mp hb) hq.ne'

/-- Supply the finite prefix solution only; the infinite tail is assigned
automatically, even when there is more than one commensurability class. -/
theorem join_finite_infinite {G : Type*} [Group G] {m k : ℕ}
    (a : Fin m → G) (b : Fin k → G)
    (ha : ∀ i, IsOfFinOrder (a i)) (hb : ∀ i, orderOf (b i)=0)
    (hbi : Function.Injective b)
    (hfin : ∃ σ : Equiv.Perm (Fin m),
      Function.Injective (fun i => (a (σ i))^(i.val+1))) :
    ∃ π : Equiv.Perm (Fin (m+k)), Function.Injective
      (fun i => (Sum.elim a b (finSumFinEquiv.symm (π i)))^(i.val+1)) := by
  obtain ⟨σ,hσ⟩ := hfin
  obtain ⟨τ,hτ⟩ := InfiniteGlobal.all_infinite_matching b hbi hb
    (fun i => m+i.val+1) (by
      intro i j hij
      change m+i.val+1 < m+j.val+1
      exact Nat.add_lt_add_right (Nat.add_lt_add_left hij m) 1)
    (by intro i; change 0 < m+i.val+1; omega)
  exact concatenate_matches a b
    (fun i j _ _ _ hq => finite_infinite_separate (ha i) (hb j) hq) σ hσ τ hτ

#print axioms finite_infinite_separate
#print axioms join_finite_infinite
end SunDistinctPowers.MainAssembly

namespace SunDistinctPowers.MainAssembly

/-- Transport the finite-prefix/infinite-tail construction to an arbitrary
input enumeration. The finite solver may use the original total n; it
must not be assumed that the size of the finite part exceeds N. -/
theorem original_enumeration_of_finite_solver {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G) (ha : Function.Injective a)
    (finiteSolver : ∀ m ≤ n, ∀ x : Fin m → G, Function.Injective x →
      (∀ i, IsOfFinOrder (x i)) →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (x (σ i))^(i.val+1))) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => (a (σ i))^(i.val+1)) := by
  classical
  let P : Fin n → Prop := fun i => IsOfFinOrder (a i)
  let A := {i : Fin n // P i}
  let B := {i : Fin n // ¬ P i}
  let m := Fintype.card A
  let k := Fintype.card B
  let φ : Fin m ≃ A := (Fintype.equivFin A).symm
  let ψ : Fin k ≃ B := (Fintype.equivFin B).symm
  let E : Fin (m+k) ≃ Fin n :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr φ ψ).trans (Equiv.sumCompl P))
  have hn : m+k=n := by simpa using Fintype.card_congr E
  let af (i : Fin m) : G := a (φ i).val
  let bi (i : Fin k) : G := a (ψ i).val
  have hfin := finiteSolver m (by omega) af
    (ha.comp (Subtype.val_injective.comp φ.injective)) (fun i => (φ i).property)
  obtain ⟨π,hπ⟩ := join_finite_infinite af bi (fun i => (φ i).property)
    (fun i => orderOf_eq_zero ((ψ i).property))
    (ha.comp (Subtype.val_injective.comp ψ.injective)) hfin
  let S : Fin n ≃ Fin (m+k) := finCongr hn.symm
  have hval (i : Fin n) : (S i).val=i.val := rfl
  have hEval (i : Fin (m+k)) : a (E i)=Sum.elim af bi (finSumFinEquiv.symm i) := by
    change a (Equiv.sumCompl P (Equiv.sumCongr φ ψ (finSumFinEquiv.symm i))) = _
    generalize finSumFinEquiv.symm i = j
    cases j <;> rfl
  refine ⟨S.trans (π.trans E),?_⟩
  intro i j h
  apply S.injective
  apply hπ
  change (a (E (π (S i))))^(i.val+1) = (a (E (π (S j))))^(j.val+1) at h
  simpa only [hEval,hval] using h

#print axioms original_enumeration_of_finite_solver
end SunDistinctPowers.MainAssembly

namespace SunDistinctPowers.MainAssembly

universe u

/-- Only the finite-order part remains in the arbitrary group target.
The parameter n is the ambient exponent bound including the infinite tail. -/
def EventualFinitePartDistinctPowers : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ (G : Type u) [Group G],
    (∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1)) →
    ∀ m ≤ n, ∀ x : Fin m → G, Function.Injective x →
      (∀ i, IsOfFinOrder (x i)) →
      ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (x (σ i))^(i.val+1))

theorem asymptotic_of_finite_part (h : EventualFinitePartDistinctPowers.{u}) :
    EventualSunDistinctPowers.{u} := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro n hn G _ horders a ha
  exact original_enumeration_of_finite_solver a ha (hN n hn G horders)

#print axioms asymptotic_of_finite_part
end SunDistinctPowers.MainAssembly

namespace SunDistinctPowers.MainAssembly

/-- The modular solver supplies the finite-order, at-least-three-element
case on any consecutive block whose endpoint is at most the original n. -/
theorem finite_large_class_of_blocks {G : Type*} [Group G] {n r m : ℕ}
    (horders : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ n+1))
    (hm : 3 ≤ m) (hr : r+m ≤ n)
    (x : G) (hx : IsOfFinOrder x) (hx1 : 1<orderOf x)
    (y : Fin m → G) (hy : Function.Injective y)
    (hgroup : ∀ i, Subgroup.zpowers (y i) = Subgroup.zpowers x)
    (blockSolver : ∀ d : ℕ, 1<d → n+1<d.minFac →
      ∀ q : Fin m → (ZMod d)ˣ, Function.Injective q →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective
          (fun i => (r+(i.val:ZMod d)+1)*((q (σ i):(ZMod d)ˣ):ZMod d))) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (y (σ i))^(r+i.val+1)) := by
  have hp := minFac_order_gt_bound n horders x hx1
  apply finite_generator_class_matching x hx y hy hgroup (fun i => r+i.val+1)
  intro q hq
  obtain ⟨σ,hσ⟩ := blockSolver (orderOf x) hx1 hp q hq
  exact ⟨σ,by simpa only [Nat.cast_add,Nat.cast_one] using hσ⟩

#print axioms finite_large_class_of_blocks
end SunDistinctPowers.MainAssembly

