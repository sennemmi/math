import Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Tactic.Abel

/-! Sort the images in a free quotient. In a tied row the discarded torsion
is killed by doubling, and injectivity of the undoubled input suffices. -/
namespace Sun34
open scoped DirectSum
universe u
variable {G : Type u} [AddCommGroup G]

def BothSame {I : Type*} (a b : I → G) : Prop :=
  ∃ e : Equiv.Perm I, (Function.Injective fun i => value false (a i) (b (e i))) ∧
    (Function.Injective fun i => value true (a i) (b (e i)))

theorem sorted_by_quotient {Q : Type*} [AddCommGroup Q] [LinearOrder Q]
    [IsOrderedAddMonoid Q] (q : G →+ Q)
    (hk : ∀ x y : G, q x = q y → x+x = y+y)
    {n : ℕ} (a b : Fin n → G) (ha : Function.Injective a) (hb : Function.Injective b) :
    BothSame a b := by
  classical
  let p := Tuple.sort (q ∘ a)
  let t := Tuple.sort (q ∘ b)
  let aa := a ∘ p
  let bb := b ∘ t
  have ma : Monotone (q ∘ aa) := Tuple.monotone_sort (q ∘ a)
  have mb : Monotone (q ∘ bb) := Tuple.monotone_sort (q ∘ b)
  have go (s : Bool) {i j : Fin n} (hij : i ≤ j)
      (eq : value s (aa i) (bb i) = value s (aa j) (bb j)) : i = j := by
    have h₁ : q (aa i) ≤ q (aa j) := ma hij
    have h₂ : q (bb i) ≤ q (bb j) := mb hij
    have ee := congrArg q eq
    cases s with
    | false =>
      simp only [value, Bool.false_eq_true, ↓reduceIte, map_add] at ee
      have hbq : q (bb i) = q (bb j) := by
        apply h₂.eq_of_not_lt
        intro lt
        exact (ne_of_lt (add_lt_add_of_le_of_lt h₁ (add_lt_add lt lt))) ee
      have hbb := hk _ _ hbq
      apply (ha.comp p.injective)
      change aa i = aa j
      exact add_right_cancel (by simpa only [value, Bool.false_eq_true, ↓reduceIte, hbb] using eq)
    | true =>
      simp only [value, ↓reduceIte, map_add] at ee
      have haq : q (aa i) = q (aa j) := by
        apply h₁.eq_of_not_lt
        intro lt
        exact (ne_of_lt (add_lt_add_of_lt_of_le (add_lt_add lt lt) h₂)) ee
      have haa := hk _ _ haq
      apply (hb.comp t.injective)
      change bb i = bb j
      exact add_left_cancel (by simpa only [value, ↓reduceIte, haa] using eq)
  have back (s : Bool) : Function.Injective fun i => value s (a i) (b ((p.symm.trans t) i)) := by
    intro i j hh
    have h' : value s (aa (p.symm i)) (bb (p.symm i)) =
        value s (aa (p.symm j)) (bb (p.symm j)) := by simpa [aa, bb] using hh
    apply p.symm.injective
    rcases le_total (p.symm i) (p.symm j) with h | h
    · exact go s h h'
    · exact (go s h h'.symm).symm
  exact ⟨p.symm.trans t, back false, back true⟩

private theorem finiteImage {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) {a : A} (h : IsOfFinAddOrder a) : IsOfFinAddOrder (f a) := by
  obtain ⟨k,hk,hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k,hk,by simpa using congrArg f hka⟩

theorem torsion_killed_fg [AddGroup.FG G] (ht : ∀ x : G, IsOfFinAddOrder x → x+x=0)
    {n : ℕ} (a b : Fin n → G) (ha : Function.Injective a) (hb : Function.Injective b) :
    BothSame a b := by
  classical
  obtain ⟨r,ι,fι,p,hp,k,⟨e⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  letI : Fintype ι := fι
  letI (i : ι) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let T := ⨁ i : ι, ZMod (p i ^ k i)
  letI : Finite T := Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
  let q : G →+ Lex (Fin r → ℤ) := {
    toFun := fun x => toLex (fun i => (e x).1 i)
    map_zero' := by apply congrArg toLex; funext i; simp
    map_add' := by intro x y; apply congrArg toLex; funext i; simp }
  apply sorted_by_quotient q _ a b ha hb
  intro x y h
  have hfree : (e x).1 = (e y).1 := by
    ext i
    exact congrFun (congrArg ofLex h) i
  let liftT : T →+ G := e.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
  have ident : liftT (e (x-y)).2 = x-y := by
    apply e.injective
    apply Prod.ext
    · simp [liftT, hfree]
    · simp [liftT]
  have ho := finiteImage liftT (isOfFinAddOrder_of_finite ((e (x-y)).2 : T))
  rw [ident] at ho
  have hx := ht _ ho
  have hh : (x+x)-(y+y)=0 := by
    calc (x+x)-(y+y) = (x-y)+(x-y) := by abel
         _ = 0 := hx
  exact sub_eq_zero.mp hh

/-- The ambient group is arbitrary, and the same permutation works both ways. -/
theorem torsion_killed_by_two (ht : ∀ x : G, IsOfFinAddOrder x → x+x=0)
    {n : ℕ} (a b : Fin n → G) (ha : Function.Injective a) (hb : Function.Injective b) :
    BothSame a b := by
  classical
  let S := Finset.univ.image a ∪ Finset.univ.image b
  let H := AddSubgroup.closure (↑S : Set G)
  letI : AddGroup.FG H := inferInstanceAs (AddGroup.FG (AddSubgroup.closure ((S : Finset G) : Set G)))
  let aa (i : Fin n) : H := ⟨a i, AddSubgroup.subset_closure (by simp [S])⟩
  let bb (i : Fin n) : H := ⟨b i, AddSubgroup.subset_closure (by simp [S])⟩
  have hk (x : H) (h : IsOfFinAddOrder x) : x+x=0 :=
    Subtype.ext (ht _ (finiteImage H.subtype h))
  obtain ⟨e, e₁, e₂⟩ := torsion_killed_fg hk aa bb (fun _ _ h => ha (congrArg Subtype.val h))
    (fun _ _ h => hb (congrArg Subtype.val h))
  refine ⟨e, ?_, ?_⟩
  · intro i j h
    exact e₁ (Subtype.ext h)
  · intro i j h
    exact e₂ (Subtype.ext h)

#print axioms sorted_by_quotient
#print axioms torsion_killed_by_two
end Sun34
