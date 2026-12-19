import Basic
import Mathlib.Tactic

namespace Sun34.PaperC.DAG
open Function
variable {I J G : Type*} [AddCommGroup G]

/-- Arbitrary independent row/column relabellings preserve fixed orientation. -/
theorem relabel (s : Bool) (a b : I → G) (p q : J ≃ I) :
    Matches (a ∘ p) (b ∘ q) s ↔ Matches a b s := by
  constructor
  · rintro ⟨σ,hi⟩
    refine ⟨p.symm.trans (σ.trans q),?_⟩
    intro x y h
    apply p.symm.injective
    apply hi
    simpa [Function.comp_def] using h
  · rintro ⟨σ,hi⟩
    refine ⟨p.trans (σ.trans q.symm),?_⟩
    intro x y h
    apply p.injective
    apply hi
    simpa [Function.comp_def] using h

/-- Normalizing two specified distinct labels is possible without assuming a
particular enumeration procedure for permutations. -/
theorem position_pair {i j u v : I} (hij : i≠j) (huv : u≠v) :
    ∃ p : Equiv.Perm I, p i=u ∧ p j=v := by
  classical
  let s:=Equiv.swap i u
  have si : s i=u := Equiv.swap_apply_left ..
  have sj : s j≠u := fun h => hij (s.injective (si.trans h.symm))
  let t:=Equiv.swap (s j) v
  refine ⟨s.trans t,?_,?_⟩
  · change t (s i)=u
    rw [si]
    exact Equiv.swap_apply_of_ne_of_ne sj.symm huv
  · exact Equiv.swap_apply_left ..

def optionPerm (p : Equiv.Perm I) : Equiv.Perm (Option I) where
  toFun := Option.map p
  invFun := Option.map p.symm
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp

theorem unique_new {F : Option I → G} (hi : Injective (fun x => F (some x)))
    (bad : ¬Injective F) : ∃! i : I, F none=F (some i) := by
  have hit : ∃ i, F none=F (some i) := by
    by_contra! h
    apply bad
    intro x y e
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some j => exact False.elim (h j e)
    | some i =>
      cases y with
      | none => exact False.elim (h i e.symm)
      | some j => exact congrArg some (hi e)
  obtain ⟨i,h⟩:=hit
  exact ⟨i,h,fun j hj=>hi (hj.symm.trans h)⟩

/-- Formal six-row root rule (in fact valid at any size): a single
successful deletion implies an extension with exactly one collision if both
whole orientations fail. No integer-DAG certificate is hidden in this lemma. -/
theorem unique_extension (a b : Option I → G)
    (minor : EitherMatch (fun i => a (some i)) (fun i => b (some i)))
    (bad : ¬EitherMatch a b) :
    ∃ s : Bool, ∃ p : Equiv.Perm (Option I), p none=none ∧
      Injective (fun i => value s (a (some i)) (b (p (some i)))) ∧
      ∃! i : I, value s (a none) (b (p none)) =
        value s (a (some i)) (b (p (some i))) := by
  have run (s : Bool) (p : Equiv.Perm I)
      (h : Injective fun i => value s (a (some i)) (b (some (p i)))) :
      ∃ q : Equiv.Perm (Option I), q none=none ∧
        Injective (fun i => value s (a (some i)) (b (q (some i)))) ∧
        ∃! i : I, value s (a none) (b (q none)) =
           value s (a (some i)) (b (q (some i))) := by
    refine ⟨optionPerm p,rfl,h,unique_new (F:=fun t => value s (a t) (b (optionPerm p t))) h ?_⟩
    intro yes
    apply bad
    cases s with
    | false => exact Or.inl ⟨optionPerm p,yes⟩
    | true => exact Or.inr ⟨optionPerm p,yes⟩
  rcases minor with ⟨p,h⟩ | ⟨p,h⟩
  · exact ⟨false,run _ p h⟩
  · exact ⟨true,run _ p h⟩

/-- The unordered pair is genuinely unique, which justifies requiring every
other identity comparison to be nonzero in the six-row DAG. -/
theorem others_separate (F : Option I → G) (hi : Injective (fun i => F (some i)))
    {u : I} (hu : F none=F (some u)) {x y : Option I} (ne : x≠y) (same : F x=F y) :
    (x=none ∧ y=some u) ∨ (x=some u ∧ y=none) := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim (ne rfl)
    | some v => exact Or.inl ⟨rfl,congrArg some (hi (same.symm.trans hu))⟩
  | some v =>
    cases y with
    | none => exact Or.inr ⟨congrArg some (hi (same.trans hu)),rfl⟩
    | some w => exact False.elim (ne (congrArg some (hi same)))

#print axioms relabel
#print axioms position_pair
#print axioms unique_extension
#print axioms others_separate
end Sun34.PaperC.DAG
