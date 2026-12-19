import Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Logic.Equiv.Sum

/-! Removal of a rectangular set of whole coset blocks.  Indices keep all
individual labels (including repeated doubled labels). The two orientations
use exactly the same transpose on the removed rectangle. -/
namespace Sun34.Rectangle
universe u v
variable {G Q : Type*} [AddCommGroup G] [AddCommGroup Q]
variable {J I A B : Type*}

/-- The first index is the coset block. Every block differs from every
other and from the unused labels, as detected by the quotient map. -/
structure Blocks (q : G →+ Q) (a : (J×I) ⊕ A → G) : Prop where
  separate : ∀ j i j' i', q (a (.inl (j,i)))=q (a (.inl (j',i'))) → j=j'
  fromRest : ∀ j i x, q (a (.inl (j,i)))≠q (a (.inr x))

/-- Block histograms agree after choosing an ordering within each block. -/
def SameHistogram (a : (J×I) ⊕ A → G) : Prop :=
  ∀ j j' i, a (.inl (j,i))+a (.inl (j,i))=a (.inl (j',i))+a (.inl (j',i))

def extend (e : A ≃ B) : ((J×I) ⊕ A) ≃ ((I×J) ⊕ B) :=
  (Equiv.prodComm J I).sumCongr e

theorem forward (q : G →+ Q) (a : (J×I) ⊕ A → G) (b : (I×J) ⊕ B → G)
    (ha : Function.Injective a) (blocks : Blocks q a) (same : SameHistogram b)
    (β : Q) (common : ∀ y, q (b y+b y)=β) (e : A ≃ B)
    (rest : Function.Injective fun i : A => value false (a (.inr i)) (b (.inr (e i)))) :
    Function.Injective fun i => value false (a i) (b (extend e i)) := by
  have pr {x y : (J×I) ⊕ A} (h : value false (a x) (b (extend e x))=
        value false (a y) (b (extend e y))) : q (a x)=q (a y) := by
    have eq := congrArg q h
    change q (a x+(b (extend e x)+b (extend e x)))=q (a y+(b (extend e y)+b (extend e y))) at eq
    simpa only [map_add (f:=q) (a x),map_add (f:=q) (a y),common,add_left_inj] using eq
  intro x y h
  cases x with
  | inl x =>
    obtain ⟨j,i⟩ := x
    cases y with
    | inl y =>
      obtain ⟨j',i'⟩ := y
      have hej := blocks.separate j i j' i' (pr h)
      subst j'
      change a (.inl (j,i))+(b (.inl (i,j))+b (.inl (i,j)))=
        a (.inl (j,i'))+(b (.inl (i',j))+b (.inl (i',j))) at h
      rw [same i i' j] at h
      exact ha (add_right_cancel h)
    | inr y => exact (blocks.fromRest j i y (pr h)).elim
  | inr x =>
    cases y with
    | inl y =>
      obtain ⟨j,i⟩ := y
      exact (blocks.fromRest j i x (pr h).symm).elim
    | inr y => exact congrArg Sum.inr (rest h)

lemma flip {a a' b b' : G} : value true a b=value true a' b' ↔ value false b a=value false b' a' := by
  simp [value,add_comm,add_left_comm,add_assoc]

theorem reverse (q : G →+ Q) (a : (J×I) ⊕ A → G) (b : (I×J) ⊕ B → G)
    (hb : Function.Injective b) (blocks : Blocks q b) (same : SameHistogram a)
    (α : Q) (common : ∀ x, q (a x+a x)=α) (e : A ≃ B)
    (rest : Function.Injective fun i : A => value true (a (.inr i)) (b (.inr (e i)))) :
    Function.Injective fun i => value true (a i) (b (extend e i)) := by
  have revrest : Function.Injective fun j : B => value false (b (.inr j)) (a (.inr (e.symm j))) := by
    intro j k h
    apply e.symm.injective
    apply rest
    simpa using flip.mpr h
  have hrev := forward q b a hb blocks same α common e.symm revrest
  have back (x : (J×I) ⊕ A) : extend e.symm (extend e x)=x := by
    cases x <;> simp [extend]
  intro x y h
  apply (extend e).injective
  apply hrev
  simpa [back] using flip.mp h

/-- For either orientation, extend the leftover matching by rectangle
transposition. For concrete subgroups H take q the quotient hom G→G/H. -/
theorem extendEither (q : G →+ Q) (a : (J×I) ⊕ A → G) (b : (I×J) ⊕ B → G)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (ba : Blocks q a) (bb : Blocks q b) (sa : SameHistogram a) (sb : SameHistogram b)
    (α β : Q) (ca : ∀ x, q (a x+a x)=α) (cb : ∀ y, q (b y+b y)=β)
    (h : ∃ e : A ≃ B, ∃ s : Bool,
      Function.Injective fun x : A => value s (a (.inr x)) (b (.inr (e x)))) :
    ∃ e : ((J×I) ⊕ A) ≃ ((I×J) ⊕ B), ∃ s : Bool,
      Function.Injective fun x => value s (a x) (b (e x)) := by
  obtain ⟨e,s,h⟩ := h
  cases s with
  | false => exact ⟨extend e,false,forward q a b ha ba sb β cb e h⟩
  | true => exact ⟨extend e,true,reverse q a b hb bb sa α ca e h⟩

#print axioms extendEither
end Sun34.Rectangle