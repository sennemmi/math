import TwoShifts
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Image

/-! Entire shift cycles must be used or discarded as blocks; a set without an
entire cycle can take every quota. All statements preserve finite-set labels. -/
namespace Sun34.Binary
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Stable (A : Finset G) (t : G) : Prop := ∀ x ∈ A, x+t ∈ A
def Allowed (A : Finset G) (t : G) (k : ℕ) : Prop :=
  ∃ P ⊆ A, P.card=k ∧ ∀ x ∈ P, x+t∈A → x+t∈P
def Orbit (A : Finset G) (t : G) : Prop := ∃ x, ∀ k : ℕ, x+k•t∈A

lemma stable_back {A : Finset G} {t : G} (h : Stable A t) (x : G) : x+t∈A ↔ x∈A := by
  have hs : A.image (·+t) ⊆ A := by
    intro y hy; obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact h z hz
  have he : A.image (·+t) = A := Finset.eq_of_subset_of_card_le hs (by
    rw [card_image_of_injective _ (fun _ _ e => add_right_cancel e)])
  refine ⟨fun hx => ?_, h x⟩
  rw [← he] at hx
  obtain ⟨y,hy,e⟩ := mem_image.mp hx
  exact (add_right_cancel e) ▸ hy

lemma stable_orbit {A : Finset G} {t : G} (h : Stable A t) (hne : A.Nonempty) : Orbit A t := by
  obtain ⟨x,hx⟩ := hne
  refine ⟨x, fun k => ?_⟩
  induction k with
  | zero => simpa using hx
  | succ k ih => simpa [succ_nsmul,add_assoc] using h (x+k•t) ih

lemma acyclic_allowed {A : Finset G} {t : G} (hn : ¬Orbit A t) {k : ℕ} (hk : k ≤ A.card) :
    Allowed A t k := by
  classical
  have hno : ¬HasOrbit (fun i : (↑A : Type _) => (i:G)) t := by
    rintro ⟨i,h⟩
    apply hn
    refine ⟨(i:G),fun k => ?_⟩
    obtain ⟨j,hj⟩ := h k
    simpa [← hj] using j.property
  obtain ⟨P,hcard,hcl⟩ := all_quotas_of_no_orbit (fun i : (↑A : Type _) => (i:G)) t hno k (by simpa using hk)
  let val : (↑A : Type _) ↪ G := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨P.map val,?_,by simpa using hcard,?_⟩
  · intro x hx
    obtain ⟨i,-,rfl⟩ := mem_map.mp hx
    exact i.property
  · intro x hx hxt
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    let j : (↑A : Type _) := ⟨val i+t,hxt⟩
    exact mem_map.mpr ⟨j,hcl i hi j rfl,rfl⟩

lemma extract_tile {A : Finset G} {t : G} (hp : 0 < addOrderOf t) (ho : Orbit A t) :
    ∃ O ⊆ A, O.card = addOrderOf t ∧ Stable O t := by
  obtain ⟨x,hx⟩ := ho
  let m := addOrderOf t
  let f (i : Fin m) := x + (i:ℕ) • t
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf i.isLt j.isLt (add_left_cancel h)
  let O := univ.image f
  refine ⟨O,?_,by simp [O,card_image_of_injective _ inj,m],?_⟩
  · intro y hy
    obtain ⟨i,-,rfl⟩ := mem_image.mp hy
    exact hx i
  · intro y hy
    obtain ⟨i,-,rfl⟩ := mem_image.mp hy
    by_cases hh : (i:ℕ)+1 < m
    · exact mem_image.mpr ⟨⟨i+1,hh⟩,mem_univ _,by simp [f,succ_nsmul,add_assoc]⟩
    · have hi : (i:ℕ)+1=m := by have := i.isLt; omega
      exact mem_image.mpr ⟨⟨0,hp⟩,mem_univ _,by
        change x+0•t = x+(i:ℕ)•t+t
        rw [add_assoc, ←succ_nsmul, hi]
        simp [m]⟩

/-- The positive order is the tile size.  Vanishing leftover volume is equivalent
to invariance of the entire input; different cycles may be chosen independently. -/
theorem quotas (A : Finset G) (t : G) (hp : 0 < addOrderOf t) :
    ∃ f u : ℕ, A.card = addOrderOf t*f+u ∧ (u=0 ↔ Stable A t) ∧
      ∀ j ≤ f, ∀ v ≤ u, Allowed A t (addOrderOf t*j+v) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ho : Orbit A t
    · obtain ⟨O,hO,hoC,hS⟩ := extract_tile hp ho
      let B := A \ O
      have split : B.card+O.card = A.card := card_sdiff_add_card_eq_card hO
      have hsB : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun h =>
        have he : B.card=A.card := congrArg Finset.card h
        by omega⟩
      obtain ⟨f,u,cf,st,qu⟩ := ih B hsB
      have memB (x : G) : x∈B ↔ x∈A ∧ x∉O := mem_sdiff
      have sb : Stable A t ↔ Stable B t := by
        constructor
        · intro h x hx
          obtain ⟨ha,hn⟩ := (memB x).mp hx
          exact (memB _).mpr ⟨h x ha,(stable_back hS x).not.mpr hn⟩
        · intro h x hx
          by_cases ho : x∈O
          · exact hO (hS x ho)
          · exact ((memB _).mp (h x ((memB x).mpr ⟨hx,ho⟩))).1
      refine ⟨f+1,u,?_,st.trans sb.symm,?_⟩
      · rw [Nat.mul_succ]
        omega
      · intro j hj v hv
        by_cases hle : j≤f
        · obtain ⟨P,ps,pc,pcl⟩ := qu j hle v hv
          refine ⟨P,fun x hx => ((memB x).mp (ps hx)).1,pc,?_⟩
          intro x hx hxt
          exact pcl x hx ((memB _).mpr ⟨hxt,(stable_back hS x).not.mpr ((memB x).mp (ps hx)).2⟩)
        · have he : j=f+1 := by omega
          obtain ⟨P,ps,pc,pcl⟩ := qu f le_rfl v hv
          have dis : Disjoint P O := Finset.disjoint_left.mpr (by intro x hx hox; exact ((memB x).mp (ps hx)).2 hox)
          refine ⟨P ∪ O,union_subset (fun x hx => ((memB x).mp (ps hx)).1) hO,?_,?_⟩
          · rw [Finset.card_union_of_disjoint dis,pc,hoC,he,Nat.mul_succ]
            omega
          · intro x hx hxt
            rcases mem_union.mp hx with hx | hx
            · apply mem_union_left
              exact pcl x hx ((memB _).mpr ⟨hxt,(stable_back hS x).not.mpr ((memB x).mp (ps hx)).2⟩)
            · exact mem_union_right _ (hS x hx)
    · refine ⟨0,A.card,by simp,?_,?_⟩
      · constructor
        · intro e
          have ea := Finset.card_eq_zero.mp e
          simp [ea,Stable]
        · intro h
          by_contra hh
          exact ho (stable_orbit h (Finset.card_pos.mp (Nat.pos_of_ne_zero hh)))
      · intro j hj v hv
        have e : j=0 := by omega
        simpa [e] using acyclic_allowed ho hv

#print axioms quotas
end Sun34.Binary
