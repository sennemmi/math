import EightSeedScoreBound
import EightCollisionUnion

namespace SunDistinctPowers.EightLocal
open scoped BigOperators

private def rowsFor {m : ℕ} {R : Type*} [DecidableEq R] (M : Fin m → Fin m → R)
    (a b : Fin m) : Finset (Fin m × Fin m) := Finset.univ.filter
      fun p => p.1 ≠ p.2 ∧ M p.1 a = M p.2 b

def pairScore {m : ℕ} {R : Type*} [DecidableEq R] (M : Fin m → Fin m → R)
    (a b : Fin m) : ℕ := if a=b then 0 else (rowsFor M a b).card

theorem pairScore_symm {m : ℕ} {R : Type*} [DecidableEq R] (M : Fin m → Fin m → R)
    (a b : Fin m) : pairScore M a b = pairScore M b a := by
  by_cases h : a=b
  · simp [pairScore,h]
  have hs : b ≠ a := fun he => h he.symm
  simp only [pairScore,if_neg h,if_neg hs]
  have he : (rowsFor M a b).image Prod.swap = rowsFor M b a := by
    ext ⟨i,j⟩
    constructor
    · intro hh
      obtain ⟨⟨k,l⟩,hk,he⟩ := Finset.mem_image.mp hh
      change (l,k) = (i,j) at he
      cases he
      obtain ⟨_,hna,hn⟩ := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hna.symm,hn.symm⟩
    · intro hh
      obtain ⟨_,hne,he⟩ := Finset.mem_filter.mp hh
      exact Finset.mem_image.mpr ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hne.symm,he.symm⟩,rfl⟩
  rw [← he,Finset.card_image_of_injOn (show Function.Injective (Prod.swap : Fin m × Fin m → _) from
    Prod.swap_injective).injOn]

/-- Exact relation between the union-bound event count and the
symmetric directed graph score used in seed certificates. -/
theorem twice_event_card_eq_directed {m : ℕ} {R : Type*} [DecidableEq R]
    (M : Fin m → Fin m → R) :
    2*(collisionEvents M).card = directedScore (pairScore M) Finset.univ := by
  classical
  let A := collisionEvents M
  let E : Finset (CollisionEvent m) := Finset.univ.filter fun e =>
    e.1 ≠ e.2.1 ∧ e.2.2.1 ≠ e.2.2.2 ∧ M e.1 e.2.2.1 = M e.2.1 e.2.2.2
  let rev (e : CollisionEvent m) : CollisionEvent m := (e.2.1,e.1,e.2.2.2,e.2.2.1)
  have hinv (e : CollisionEvent m) : rev (rev e) = e := by rcases e with ⟨i,j,a,b⟩; rfl
  have he : E = A ∪ A.image rev := by
    ext ⟨i,j,a,b⟩
    constructor
    · intro h
      have ⟨hij,hab,hc⟩ := (Finset.mem_filter.mp h).2
      apply Finset.mem_union.mpr
      rcases lt_or_gt_of_ne hab with hab|hab
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hab,hc⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨(j,i,b,a),Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,hij.symm,hab,hc.symm⟩,rfl⟩)
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · have ⟨hij,hab,hc⟩ := (Finset.mem_filter.mp h).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hab.ne,hc⟩
      · obtain ⟨⟨k,l,c,d⟩,hh,hr⟩ := Finset.mem_image.mp h
        change (l,k,d,c) = (i,j,a,b) at hr
        cases hr
        have ⟨hij,hab,hc⟩ := (Finset.mem_filter.mp hh).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij.symm,hab.ne',hc.symm⟩
  have hdis : Disjoint A (A.image rev) := by
    rw [Finset.disjoint_left]
    rintro ⟨i,j,a,b⟩ h hh
    obtain ⟨⟨k,l,c,d⟩,hk,hr⟩ := Finset.mem_image.mp hh
    change (l,k,d,c) = (i,j,a,b) at hr
    cases hr
    exact lt_asymm (Finset.mem_filter.mp h).2.2.1 (Finset.mem_filter.mp hk).2.2.1
  have hc : E.card = 2*A.card := by
    rw [he,Finset.card_union_of_disjoint hdis,Finset.card_image_of_injOn
      ((show Function.LeftInverse rev rev from hinv).injective.injOn)]
    omega
  change 2*A.card = _
  rw [← hc]
  have hf : (E : Set (CollisionEvent m)).MapsTo (fun e => e.2.2)
      (Finset.univ : Finset (Fin m × Fin m)) := fun _ _ => Finset.mem_univ _
  rw [Finset.card_eq_sum_card_fiberwise hf]
  unfold directedScore
  rw [← Finset.sum_product' Finset.univ Finset.univ (pairScore M)]
  rw [Finset.univ_product_univ]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ _
  by_cases hh : a=b
  · subst b
    have hzero : (E.filter fun e => e.2.2 = (a,a)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨i,j,k,l⟩ hz
      have ⟨hE,hkl⟩ := Finset.mem_filter.mp hz
      change (k,l) = (a,a) at hkl
      cases hkl
      exact (Finset.mem_filter.mp hE).2.2.1 rfl
    simp [hzero,pairScore]
  · have he' : (E.filter (fun e => e.2.2 = (a,b))) =
        (rowsFor M a b).image (fun r => (r.1,r.2,a,b)) := by
      ext ⟨i,j,k,l⟩
      constructor
      · intro hz
        have ⟨hE,hkl⟩ := Finset.mem_filter.mp hz
        change (k,l) = (a,b) at hkl
        cases hkl
        have hR := (Finset.mem_filter.mp hE).2
        exact Finset.mem_image.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR.1,hR.2.2⟩,rfl⟩
      · intro hz
        obtain ⟨⟨q,r⟩,hq,he⟩ := Finset.mem_image.mp hz
        change (q,r,a,b) = (i,j,k,l) at he
        cases he
        have hR := (Finset.mem_filter.mp hq).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hR.1,hh,hR.2⟩,rfl⟩
    rw [he',Finset.card_image_of_injOn]
    · simp [pairScore,hh]
    · intros x _ y _ h
      exact Prod.ext (congrArg (fun e : CollisionEvent m => e.1) h) (congrArg (fun e : CollisionEvent m => e.2.1) h)

#print axioms pairScore_symm
#print axioms twice_event_card_eq_directed
end SunDistinctPowers.EightLocal
