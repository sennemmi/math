import DensePrimeMixedParityLift
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Tactic.Abel

/-! Transport perfect rainbow matchings across complement equivalences and
the cyclic representative map, including independent translations and
multiplicative exponent coordinates. -/

namespace DensePrime.TwoHoleTransport

abbrev Complement {A : Type*} (a b : A) := {x : A // x≠a ∧ x≠b}

def Matching {A B C : Type*} (colour : A → B → C) (a b : A) (d e : B) : Prop :=
  ∃ f : Complement a b → Complement d e, Function.Bijective f ∧
    Function.Injective (fun x => colour x.val (f x).val)

def complementEquiv {A B : Type*} (E : A ≃ B) (a b : A) :
    Complement a b ≃ Complement (E a) (E b) where
  toFun x := ⟨E x.val,fun h => x.property.1 (E.injective h),fun h => x.property.2 (E.injective h)⟩
  invFun y := ⟨E.symm y.val,fun h => y.property.1 (by simpa using congrArg E h),
    fun h => y.property.2 (by simpa using congrArg E h)⟩
  left_inv x := Subtype.ext (E.symm_apply_apply _)
  right_inv y := Subtype.ext (E.apply_symm_apply _)

theorem transport {A B C D E F : Type*} {op : A → B → C} {op' : D → E → F}
    {a b : A} {d e : B} (r : A ≃ D) (c : B ≃ E) (z : C → F)
    (hz : Function.Injective z) (hCompat : ∀ x y, z (op x y) = op' (r x) (c y))
    (hf : Matching op a b d e) : Matching op' (r a) (r b) (c d) (c e) := by
  obtain ⟨f,fb,fi⟩ := hf
  let R := complementEquiv r a b
  let C' := complementEquiv c d e
  let g := R.symm.trans ((Equiv.ofBijective f fb).trans C')
  refine ⟨g,g.bijective,?_⟩
  intro x y hxy
  have hcolour (w : Complement (r a) (r b)) :
      z (op (R.symm w).val (f (R.symm w)).val) = op' w.val (g w).val := by
    rw [hCompat]
    have hr : r (R.symm w).val = w.val :=
      congrArg (fun u : Complement (r a) (r b) => u.val) (R.apply_symm_apply w)
    rw [hr]
    rfl
  apply R.symm.injective
  apply fi
  apply hz
  change z (op (R.symm x).val (f (R.symm x)).val) =
    z (op (R.symm y).val (f (R.symm y)).val)
  rw [hcolour,hcolour]
  exact hxy

theorem transpose {A B C : Type*} {op : A → B → C} {a b : A} {d e : B}
    (hf : Matching op a b d e) : Matching (fun y x => op x y) d e a b := by
  obtain ⟨f,fb,fi⟩ := hf
  let g := Equiv.ofBijective f fb
  refine ⟨g.symm,g.symm.bijective,?_⟩
  intro x y he
  apply g.symm.injective
  apply fi
  have h (u : Complement d e) : f (g.symm u)=u := g.apply_symm_apply u
  change op (g.symm x).val (f (g.symm x)).val =
    op (g.symm y).val (f (g.symm y)).val
  rw [h,h]
  exact he

private def shift {G : Type*} [AddCommGroup G] (a : G) : G ≃ G where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

theorem translate {G : Type*} [AddCommGroup G] {a b d e : G} (u v : G)
    (hf : Matching (·+·) a b d e) : Matching (·+·) (a+u) (b+u) (d+v) (e+v) := by
  exact transport (shift u) (shift v) (shift (u+v)) (shift (u+v)).injective
    (fun x y => by change x+y+(u+v)=(x+u)+(y+v); abel) hf

private def residueEquiv {h a b : Nat} [NeZero (2*h)] (ha : a<2*h) (hb : b<2*h) :
    DensePrime.PathSlots.Live h a b ≃ Complement (a : ZMod (2*h)) (b : ZMod (2*h)) := by
  refine { toFun := fun x => ⟨(x.val : ZMod (2*h)), ?_, ?_⟩
           invFun := fun y => ⟨y.val.val, (ZMod.val_lt y.val), ?_, ?_⟩
           left_inv := fun x => Subtype.ext (ZMod.val_natCast_of_lt x.property.1)
           right_inv := fun y => Subtype.ext (ZMod.natCast_zmod_val y.val) }
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt x.property.1, ZMod.val_natCast_of_lt ha] at hv
    exact x.property.2.1 hv
  · intro he
    have hv := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt x.property.1, ZMod.val_natCast_of_lt hb] at hv
    exact x.property.2.2 hv
  · intro he
    apply y.property.1
    exact (ZMod.natCast_zmod_val y.val).symm.trans (congrArg (fun n : Nat => (n : ZMod (2*h))) he)
  · intro he
    apply y.property.2
    exact (ZMod.natCast_zmod_val y.val).symm.trans (congrArg (fun n : Nat => (n : ZMod (2*h))) he)

theorem residue_matching {h a b d e : Nat} (ha : a<2*h) (hb : b<2*h)
    (hd : d<2*h) (he : e<2*h) (hf : DensePrime.PathSlots.Rainbow h a b d e) :
    Matching (·+·) (a : ZMod (2*h)) (b : ZMod (2*h)) (d : ZMod (2*h)) (e : ZMod (2*h)) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  obtain ⟨f,fb,fi⟩ := hf
  let R := residueEquiv ha hb
  let C := residueEquiv hd he
  let g := R.symm.trans ((Equiv.ofBijective f fb).trans C)
  refine ⟨g,g.bijective,?_⟩
  intro x y hxy
  apply R.symm.injective
  apply fi
  have hl (u : Complement (a : ZMod (2*h)) (b : ZMod (2*h))) :
      (R.symm u).val = u.val.val := rfl
  have hr (u : Complement (a : ZMod (2*h)) (b : ZMod (2*h))) :
      (g u).val.val = (f (R.symm u)).val :=
    ZMod.val_natCast_of_lt (f (R.symm u)).property.1
  have hval := congrArg ZMod.val hxy
  simp only [ZMod.val_add,hr] at hval
  change ((R.symm x).val+(f (R.symm x)).val)%(2*h) =
    ((R.symm y).val+(f (R.symm y)).val)%(2*h)
  simpa only [hl] using hval

/-- Normalized mixed-parity case in the additive cyclic group. -/
theorem mixed_residue {m a b : Nat} (hm : 2≤m) (ha₀ : 0<a) (ha : a<m) (hb : b<m)
    (r₀ ra c₀ cb : Bool) :
    Matching (·+·)
      (DensePrime.BinaryCarry.encode (2*m) 0 r₀ : ZMod (2*(2*m)))
      (DensePrime.BinaryCarry.encode (2*m) (2*a) ra : ZMod (2*(2*m)))
      (DensePrime.BinaryCarry.encode (2*m) 0 c₀ : ZMod (2*(2*m)))
      (DensePrime.BinaryCarry.encode (2*m) (2*b+1) cb : ZMod (2*(2*m))) := by
  apply residue_matching
  · exact DensePrime.BinaryCarry.encode_lt (by omega) _
  · exact DensePrime.BinaryCarry.encode_lt (by omega) _
  · exact DensePrime.BinaryCarry.encode_lt (by omega) _
  · exact DensePrime.BinaryCarry.encode_lt (by omega) _
  · exact DensePrime.MixedParityLift.mixed_parity_rainbow hm ha₀ ha hb _ _ _ _

theorem multiplicative_coordinates {n : Nat} {G : Type*} [Mul G]
    (E : ZMod n ≃ G) (hE : ∀ x y, E (x+y)=E x * E y)
    {a b d e : ZMod n} (hf : Matching (·+·) a b d e) :
    Matching (·*·) (E a) (E b) (E d) (E e) :=
  transport E E E E.injective hE hf

#print axioms transport
#print axioms transpose
#print axioms translate
#print axioms residue_matching
#print axioms mixed_residue
#print axioms multiplicative_coordinates

end DensePrime.TwoHoleTransport
