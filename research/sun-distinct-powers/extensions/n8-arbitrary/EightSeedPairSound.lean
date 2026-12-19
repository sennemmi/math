import EightSeedBagSound
import EightCollisionDirected

namespace SunDistinctPowers.EightLocal.SeedChecker
open scoped BigOperators

private theorem sum_map_toFinset {α : Type*} [DecidableEq α]
    (f : α → ℕ) (l : List α) (h : l.Nodup) :
    (l.map f).sum = ∑ i ∈ l.toFinset, f i := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have ⟨hb,hl⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons,ih hl,List.toFinset_cons,Finset.sum_insert]
    simpa using hb

private def asPair (p : Fin m × Fin m) : ℕ × ℕ := (p.1.val,p.2.val)

private theorem asPair_injective : Function.Injective (@asPair m) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

/-- The list count is the exact symbolic directed edge weight. -/
theorem rowFibreListScore_eq_pairScore {m d : ℕ} (hd : 1 < d)
    (x : Fin m → (ZMod d)ˣ) {a b : Fin m} (hab : a ≠ b) :
    rowFibreListScore m d (x a : ZMod d).val (x b : ZMod d).val =
        pairScore (residueCell x) a b := by
  classical
  letI : NeZero d := ⟨by omega⟩
  let val (t : Fin m) := (x t : ZMod d).val
  let P (i j : ℕ) : Prop := j ≠ i ∧ (i+1)*val a % d=(j+1)*val b % d
  let L (i : ℕ) := (List.range m).filter (fun j => decide (P i j))
  let R := (Finset.range m ×ˢ Finset.range m).filter (fun p => P p.1 p.2)
  have hl (i : ℕ) : (L i).length = ((Finset.range m).filter (P i)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext j
    simp [L]
  have hR : R.card = ∑ i ∈ Finset.range m, ((Finset.range m).filter (P i)).card := by
    have hf : (R : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range m : Set ℕ) := by
      intro p hp
      have hh := (Finset.mem_filter.mp hp).1
      exact (Finset.mem_product.mp hh).1
    rw [Finset.card_eq_sum_card_fiberwise hf]
    apply Finset.sum_congr rfl
    intro i hi
    have he : (R.filter fun p => p.1=i) =
        ((Finset.range m).filter (P i)).image (fun j => (i,j)) := by
      ext p
      rcases p with ⟨u,v⟩
      simp [R,Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨_,hv⟩,hP⟩,rfl⟩
        exact ⟨⟨hv,hP⟩,rfl⟩
      · rintro ⟨⟨hv,hP⟩,rfl⟩
        exact ⟨⟨⟨Finset.mem_range.mp hi,hv⟩,hP⟩,rfl⟩
    rw [he,Finset.card_image_of_injOn]
    exact (show Function.Injective (fun j : ℕ => (i,j)) from fun _ _ h =>
      congrArg Prod.snd h).injOn
  have hscore : rowFibreListScore m d (val a) (val b) = R.card := by
    change ((List.range m).map (fun i => (L i).length)).sum = _
    rw [sum_map_toFinset _ _ List.nodup_range, hR]
    rw [show (List.range m).toFinset = Finset.range m from by ext; simp]
    exact Finset.sum_congr rfl (fun i _ => hl i)
  rw [hscore]
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p =>
    p.1 ≠ p.2 ∧ residueCell x p.1 a = residueCell x p.2 b)
  have he (i j : Fin m) : P i.val j.val ↔
      i ≠ j ∧ residueCell x i a = residueCell x j b := by
    have hi : j.val ≠ i.val ↔ i ≠ j := by
      constructor
      · intro h e; exact h (congrArg Fin.val e.symm)
      · intro h e; exact h (Fin.ext e.symm)
    change (j.val ≠ i.val ∧ (i.val+1)*val a ≡ (j.val+1)*val b [MOD d]) ↔ _
    rw [hi,← ZMod.natCast_eq_natCast_iff]
    simp [val,residueCell,Nat.cast_mul,ZMod.natCast_zmod_val]
  have hS : S.image asPair = R := by
    ext p
    rcases p with ⟨i,j⟩
    constructor
    · intro h
      obtain ⟨⟨u,v⟩,hu,h⟩ := Finset.mem_image.mp h
      cases h
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr u.isLt,Finset.mem_range.mpr v.isLt⟩,
        (he u v).mpr ((Finset.mem_filter.mp hu).2)⟩
    · intro h
      obtain ⟨hr,hP⟩ := Finset.mem_filter.mp h
      obtain ⟨hi,hj⟩ := Finset.mem_product.mp hr
      let u : Fin m := ⟨i,Finset.mem_range.mp hi⟩
      let v : Fin m := ⟨j,Finset.mem_range.mp hj⟩
      exact Finset.mem_image.mpr ⟨(u,v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he u v).mp hP⟩,rfl⟩
  rw [← hS,Finset.card_image_of_injOn asPair_injective.injOn]
  unfold pairScore
  rw [if_neg hab]
  rfl

#print axioms rowFibreListScore_eq_pairScore
end SunDistinctPowers.EightLocal.SeedChecker