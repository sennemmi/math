import IntegerDAG
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Logic.Equiv.Fin.Basic

namespace Sun34.Four
open DAG
abbrev V := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

def u : Fin 4 → V := ![(0,0,0,0,0,0), (1,0,0,0,0,0), (0,1,0,0,0,0), (0,0,1,0,0,0)]
def v : Fin 4 → V := ![(0,0,0,0,0,0), (0,0,0,1,0,0), (0,0,0,0,1,0), (0,0,0,0,0,1)]

theorem six {P : Fin 4 → Fin 4 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j, i < j → P i j := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | assumption | (exfalso; revert h; decide)

variable {G : Type*} [AddCommGroup G]
def ev (a b : Fin 4 → G) : V →+ G where
  toFun x := x.1 • (a 1 - a 0) + x.2.1 • (a 2 - a 0) + x.2.2.1 • (a 3 - a 0)
    + x.2.2.2.1 • (b 1 - b 0) + x.2.2.2.2.1 • (b 2 - b 0) + x.2.2.2.2.2 • (b 3 - b 0)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_zsmul]; abel

theorem ev_u (a b : Fin 4 → G) (i : Fin 4) : ev a b (u i) = a i - a 0 := by
  fin_cases i <;> simp [u, ev]
theorem ev_v (a b : Fin 4 → G) (i : Fin 4) : ev a b (v i) = b i - b 0 := by
  fin_cases i <;> simp [v, ev]

lemma value_sub (s : Bool) (a b x y : G) : value s (a-x) (b-y) = value s a b - value s x y := by
  cases s <;> simp [value] <;> abel

lemma of_shift {I : Type*} {a b : I → G} {x y : G}
    (h : EitherMatch (fun i => a i - x) (fun i => b i - y)) : EitherMatch a b := by
  have go (s : Bool) (h' : Matches (fun i => a i - x) (fun i => b i - y) s) : Matches a b s := by
    obtain ⟨π, hπ⟩ := h'
    refine ⟨π, fun i j hij => hπ ?_⟩
    simpa only [value_sub, hij]
  exact h.imp (go false) (go true)

lemma of_reindex {I : Type*} {a b : I → G} (e : Equiv.Perm I)
    (h : EitherMatch (a ∘ e) (b ∘ e)) : EitherMatch a b := by
  have go (s : Bool) (h' : Matches (a ∘ e) (b ∘ e) s) : Matches a b s := by
    obtain ⟨π, hπ⟩ := h'
    refine ⟨e.symm.trans (π.trans e), ?_⟩
    intro i j hij
    apply e.symm.injective
    apply hπ
    simpa using hij
  exact h.imp (go false) (go true)

theorem two_positions {i j : Fin 4} (hij : i ≠ j) :
    ∃ e : Equiv.Perm (Fin 4), e 0 = i ∧ e 1 = j := by
  let t := Equiv.swap (0 : Fin 4) i
  have ht : t 0 = i := Equiv.swap_apply_left .. 
  have hj : t.symm j ≠ 0 := by
    intro e
    apply hij
    simpa [ht] using (congrArg t e).symm
  let s := Equiv.swap (1 : Fin 4) (t.symm j)
  refine ⟨s.trans t, ?_, ?_⟩
  · change t (Equiv.swap 1 (t.symm j) 0) = i
    rwa [Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 1) (Ne.symm hj)]
  · change t (Equiv.swap 1 (t.symm j) 1) = j
    simp

theorem fromRoot (cert : Cert u v [(1,0,0,2,0,0)]) (a b : Fin 4 → G)
    (ha : Function.Injective a) (hb : Function.Injective b) : EitherMatch a b := by
  classical
  by_contra hn
  have bad : ¬ Function.Injective (fun i => value false (a i) (b i)) :=
    fun h => hn (.inl ⟨Equiv.refl _,h⟩)
  simp only [Function.Injective, not_forall] at bad
  obtain ⟨i,j,hij⟩ := bad
  obtain ⟨heq,hne⟩ := hij
  obtain ⟨e,e0,e1⟩ := two_positions hne
  let a' := a ∘ e
  let b' := b ∘ e
  have hr : value false (a' 0) (b' 0) = value false (a' 1) (b' 1) := by
    simpa [a',b',e0,e1] using heq
  have ker : Holds (ev a' b') [(1,0,0,2,0,0)] := by
    intro x hx
    rcases List.mem_singleton.mp hx with rfl
    have h' : value false (a' 1 - a' 0) (b' 1 - b' 0) = 0 := by
      rw [value_sub, ← hr, sub_self]
    simpa [ev, value, two_zsmul] using h'
  have ua : Function.Injective ((ev a' b') ∘ u) := by
    intro i j h
    apply (ha.comp e.injective)
    simpa [ev_u, a'] using h
  have vb : Function.Injective ((ev a' b') ∘ v) := by
    intro i j h
    apply (hb.comp e.injective)
    simpa [ev_v, b'] using h
  apply hn
  apply of_reindex e
  apply of_shift (x:=a' 0) (y:=b' 0)
  simpa only [Function.comp_def, ev_u, ev_v, a', b'] using cert.sound (ev a' b') ua vb ker

#print axioms fromRoot
end Sun34.Four
