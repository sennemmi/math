import DensePrimeTwoHoleTransport

/-! Independent shifts, endpoint swaps and exact low/high coordinates
for the two-hole transport between cyclic orders h and 2h. -/
namespace DensePrime.ProjectionNormalization

open DensePrime.BinaryCarry DensePrime.TwoHoleTransport

def reduce {n d : Nat} (H : d∣n) : ZMod n →+* ZMod d := ZMod.castHom H (ZMod d)

def project (h : Nat) : ZMod (2*h) →+* ZMod h := reduce (dvd_mul_left h 2)

theorem reduce_val {n d : Nat} [NeZero n] (H : d∣n) (a : ZMod n) :
    reduce H a=(a.val:ZMod d) := by
  calc
    reduce H a=reduce H (a.val:ZMod n) := congrArg (reduce H) (ZMod.natCast_zmod_val a).symm
    _=_ := map_natCast (reduce H) a.val

theorem project_encode (h a : Nat) (b : Bool) :
    project h (encode h a b : ZMod (2*h)) = (a:ZMod h) := by
  rw [map_natCast]
  cases b <;> simp [encode]

theorem encode_project {h : Nat} (hh : 0<h) (a : ZMod (2*h)) :
    ∃ b, (encode h (project h a).val b : ZMod (2*h))=a := by
  letI : NeZero (2*h) := ⟨by omega⟩
  letI : NeZero h := ⟨by omega⟩
  obtain ⟨r,b,hr,he⟩ := encode_surj (ZMod.val_lt a)
  have hR : (encode h r b:ZMod (2*h))=a := by rw [he,ZMod.natCast_zmod_val]
  have hproj : (r:ZMod h)=project h a := by
    rw [← hR,project_encode]
  have hp : (project h a).val=r :=
    (congrArg ZMod.val hproj.symm).trans (ZMod.val_natCast_of_lt hr)
  exact ⟨b,by rwa [hp]⟩

theorem swap_cols {A B C : Type*} {op : A → B → C} {a b : A} {d e : B}
    (h : Matching op a b d e) : Matching op a b e d := by
  obtain ⟨f,hf,hc⟩ := h
  let E : Complement d e ≃ Complement e d :=
    { toFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
      invFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨E ∘ f,E.bijective.comp hf,hc⟩

theorem swap_rows {A B C : Type*} {op : A → B → C} {a b : A} {d e : B}
    (h : Matching op a b d e) : Matching op b a d e := by
  obtain ⟨f,hf,hc⟩ := h
  let E : Complement b a ≃ Complement a b :=
    { toFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
      invFun := fun x => ⟨x.val,x.property.2,x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨f ∘ E,hf.comp E.bijective,?_⟩
  intro x y he
  exact E.injective (hc he)

theorem flip_projected_column {G : Type*} [AddCommGroup G] {A C : G}
    (h : Matching (·+·) 0 A 0 (-C)) : Matching (·+·) 0 A 0 C := by
  have H := translate 0 C h
  simp only [zero_add,add_zero,neg_add_cancel] at H
  exact swap_cols H

theorem normalize_actual {G : Type*} [AddCommGroup G] {A B C D : G}
    (h : Matching (·+·) 0 (B-A) 0 (D-C)) : Matching (·+·) A B C D := by
  simpa only [zero_add,sub_add_cancel] using translate A C h

#print axioms project_encode
#print axioms encode_project
#print axioms swap_cols
#print axioms swap_rows
#print axioms flip_projected_column
#print axioms normalize_actual

end DensePrime.ProjectionNormalization
