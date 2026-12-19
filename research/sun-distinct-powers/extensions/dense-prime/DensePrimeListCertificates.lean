import DensePrimeTwoHoleTransport
import Mathlib.Data.List.Nodup

/-! A linear-sized list representation of a finite matching certificate.
The index is the subtype of certified pairs, so no enumeration of pairs
of indices is needed in the verification. -/
namespace DensePrime.ListCertificates

open DensePrime.PathSlots DensePrime.TwoHoleTransport

def Certificate (h a b c d : Nat) (w : List (Nat×Nat)) : Prop :=
    (w.map Prod.fst).Nodup ∧ (w.map Prod.snd).Nodup ∧
    (w.map (fun p => (p.1+p.2)%(2*h))).Nodup ∧
    w.all (fun p => decide ((p.1<2*h ∧ p.1≠a ∧ p.1≠b) ∧
      (p.2<2*h ∧ p.2≠c ∧ p.2≠d))) = true ∧
    (List.range (2*h)).all (fun x => decide (x≠a ∧ x≠b → x∈w.map Prod.fst)) = true ∧
    (List.range (2*h)).all (fun y => decide (y≠c ∧ y≠d → y∈w.map Prod.snd)) = true

instance (h a b c d : Nat) (w : List (Nat×Nat)) : Decidable (Certificate h a b c d w) := by
  unfold Certificate
  infer_instance

private theorem inj_of_map_nodup {A B : Type*} (f : A → B) {w : List A} (H : (w.map f).Nodup)
    {x y : A} (hx : x∈w) (hy : y∈w) (he : f x=f y) : x=y := by
  induction w with
  | nil => simp at hx
  | cons u w IH =>
    have HH := List.nodup_cons.mp (show (f u :: w.map f).Nodup from H)
    rcases List.mem_cons.mp hx with hxu | hxTail
    · rcases List.mem_cons.mp hy with hyu | hyTail
      · exact hxu.trans hyu.symm
      · exact (HH.1 (List.mem_map.mpr ⟨y,hyTail,he.symm.trans (congrArg f hxu)⟩)).elim
    · rcases List.mem_cons.mp hy with hyu | hyTail
      · exact (HH.1 (List.mem_map.mpr ⟨x,hxTail,he.trans (congrArg f hyu)⟩)).elim
      · exact IH HH.2 hxTail hyTail


/-- Convert a checked list into a perfect rainbow matching, rather than
merely checking a finite certificate in an isolated Boolean predicate. -/
theorem rainbow {h a b c d : Nat} {w : List (Nat×Nat)} (H : Certificate h a b c d w) :
    Rainbow h a b c d := by
  obtain ⟨hR,hC,hZ,hfit,hrow,hcol⟩ := H
  let I := {p : Nat×Nat // p∈w}
  let R : I → Nat := fun p => p.val.1
  let C : I → Nat := fun p => p.val.2
  refine rainbow_of_index R C ?_ ?_ ?_ ?_ ?_
  · intro x y e
    exact Subtype.ext (inj_of_map_nodup Prod.fst hR x.property y.property e)
  · intro x y e
    exact Subtype.ext (inj_of_map_nodup Prod.snd hC x.property y.property e)
  · intro x
    constructor
    · rintro ⟨hx,ha,hb⟩
      have Hx := (of_decide_eq_true (List.all_eq_true.mp hrow x (List.mem_range.mpr hx))) ⟨ha,hb⟩
      obtain ⟨p,hp,he⟩ := List.mem_map.mp Hx
      exact ⟨⟨p,hp⟩,he⟩
    · rintro ⟨p,rfl⟩
      exact (of_decide_eq_true (List.all_eq_true.mp hfit p.val p.property)).1
  · intro x
    constructor
    · rintro ⟨hx,ha,hb⟩
      have Hx := (of_decide_eq_true (List.all_eq_true.mp hcol x (List.mem_range.mpr hx))) ⟨ha,hb⟩
      obtain ⟨p,hp,he⟩ := List.mem_map.mp Hx
      exact ⟨⟨p,hp⟩,he⟩
    · rintro ⟨p,rfl⟩
      exact (of_decide_eq_true (List.all_eq_true.mp hfit p.val p.property)).2
  · intro x y e
    exact Subtype.ext (inj_of_map_nodup (fun p => (p.1+p.2)%(2*h)) hZ x.property y.property e)

#print axioms rainbow

end DensePrime.ListCertificates
