import Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Abel

namespace Sun34.PaperC.Components
open Function
variable {I J G : Type*} [AddCommGroup G]
abbrev Fiber (tag : I → J) (t : J) := {i : I // tag i = t}

def parts (tag : I → J) : I ≃ (t : J) × Fiber tag t where
  toFun i := ⟨tag i,⟨i,rfl⟩⟩
  invFun v := v.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨_,⟨i,rfl⟩⟩; rfl

def fiberPerm (tag : I → J) (p : ∀ t, Equiv.Perm (Fiber tag t)) : Equiv.Perm I :=
  (parts tag).trans ((Equiv.sigmaCongrRight p).trans (parts tag).symm)

theorem fiberPerm_apply (tag : I → J) (p : ∀ t, Equiv.Perm (Fiber tag t))
    (t : J) (i : Fiber tag t) : fiberPerm tag p i.val = (p t i).val := by
  rcases i with ⟨i,rfl⟩
  rfl

/-- Tag separation means no edge of the potential-collision graph crosses tags. -/
def Separated (tag : I → J) (a w : I → G) : Prop :=
  ∀ i j s t, a i - a j = w t - w s → tag i = tag j

/-- Local permutations assemble into one global matching. Shift labels are not
required to be distinct; tags can merge whole components into a nucleus. -/
theorem glue (tag : I → J) (a w : I → G) (sep : Separated tag a w)
    (loc : ∀ t, ∃ p : Equiv.Perm (Fiber tag t), Injective
      fun i : Fiber tag t => a i.val + w (p i).val) :
    ∃ p : Equiv.Perm I, Injective fun i => a i + w (p i) := by
  classical
  choose p hp using loc
  refine ⟨fiberPerm tag p, ?_⟩
  intro i j h
  have et : tag j = tag i := (sep i j (fiberPerm tag p i) (fiberPerm tag p j)
    (sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm,add_left_comm,add_assoc] using h))).symm
  let ii : Fiber tag (tag i) := ⟨i,rfl⟩
  let jj : Fiber tag (tag i) := ⟨j,et⟩
  have hlocal : a ii.val + w (p _ ii).val = a jj.val + w (p _ jj).val := by
    rw [← fiberPerm_apply tag p _ ii, ← fiberPerm_apply tag p _ jj]
    exact h
  exact congrArg Subtype.val (hp (tag i) hlocal)

theorem forward (tag : I → J) (a b : I → G)
    (sep : Separated tag a (fun i => b i + b i))
    (loc : ∀ t, ∃ p : Equiv.Perm (Fiber tag t), Injective fun i : Fiber tag t =>
      a i.val + (b (p i).val + b (p i).val)) : Matches a b false :=
  glue tag a _ sep loc

theorem reverse (tag : I → J) (a b : I → G)
    (sep : Separated tag b (fun i => a i + a i))
    (loc : ∀ t, ∃ p : Equiv.Perm (Fiber tag t), Injective fun i : Fiber tag t =>
      b i.val + (a (p i).val + a (p i).val)) : Matches a b true := by
  obtain ⟨p,hp⟩ := glue tag b _ sep loc
  refine ⟨p.symm, ?_⟩
  intro i j h
  apply p.symm.injective
  apply hp
  simpa [value,add_comm,add_left_comm,add_assoc] using h

/-- Any two-point difference not killed by doubling is permissive. -/
theorem two_rows {x y u v : G} (h : (x-y)+(x-y)≠0) :
    x+u≠y+v ∨ x+v≠y+u := by
  by_contra hn
  push Not at hn
  obtain ⟨h₁,h₂⟩ := hn
  have e₁ : x-y=v-u := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h₁)
  have e₂ : x-y=u-v := sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using h₂)
  apply h
  calc (x-y)+(x-y) = (v-u)+(x-y) := congrArg (fun t => t+(x-y)) e₁
       _ = (v-u)+(u-v) := congrArg (fun t => (v-u)+t) e₂
       _ = 0 := by abel

#print axioms glue
#print axioms forward
#print axioms reverse
#print axioms two_rows
end Sun34.PaperC.Components
