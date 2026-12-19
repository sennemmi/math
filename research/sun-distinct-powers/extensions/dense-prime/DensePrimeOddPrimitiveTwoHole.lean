import DensePrimeOddSlopeCRT
import DensePrimeProjectionNormalization

/-! The actual odd-base result for two nonzero unequal and non-opposite
projected holes on the jointly primitive layer. No condition on the
specific sign of the second gap is retained. -/
namespace DensePrime.OddPrimitiveTwoHole

open DensePrime.BinaryCarry DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization

def JointPrimitive {h : Nat} (a d : ZMod h) : Prop :=
  ∀ p : Nat, p.Prime → ∀ H : p∣h, reduce H a=0 → reduce H d=0 → False

def Oriented {h : Nat} (a d : ZMod h) : Prop :=
  ∀ H : 3∣h, reduce H d≠reduce H a

private theorem neg_primitive {h : Nat} {a d : ZMod h} (H : JointPrimitive a d) : JointPrimitive a (-d) := by
  intro p hp hh ha hd
  rw [map_neg,neg_eq_zero] at hd
  exact H p hp hh ha hd

/-- Modulo 3, the unique possible local slope is 1. The simultaneous
failure in both orientations forces both endpoints to be zero mod 3. -/
theorem either_orientation {h : Nat} {a d : ZMod h} (H : JointPrimitive a d) :
    Oriented a d ∨ Oriented a (-d) := by
  by_cases h3 : 3∣h
  · by_cases he : reduce h3 d=reduce h3 a
    · right
      intro h3' he'
      have H' : -(reduce h3 d)=reduce h3 a := by simpa only [map_neg] using he'
      have hz : ∀ x y : ZMod 3, x=y → -x=y → x=0 ∧ y=0 := by decide
      obtain ⟨hd,ha⟩ := hz _ _ he H'
      exact H 3 (by decide) h3 ha hd
    · exact Or.inl (fun _ => he)
  · exact Or.inl (fun hh => (h3 hh).elim)

private theorem oriented_case {h : Nat} (hh : h%2=1) (A C : ZMod (2*h))
    (primitive : JointPrimitive (project h A) (project h C))
    (good : Oriented (project h A) (project h C))
    (ha : project h A≠0) (hd : project h C≠0) (had : project h A+project h C≠0) :
    Matching (·+·) 0 A 0 C := by
  letI : NeZero h := ⟨by omega⟩
  let a := project h A
  let d := project h C
  have hp (p : Nat) (hp : p.Prime) (hph : p∣h) (ha : p∣a.val) (hd : p∣d.val) : False := by
    apply primitive p hp hph
    · rw [reduce_val]
      exact (ZMod.natCast_eq_zero_iff _ _).2 ha
    · rw [reduce_val]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
  have atThree (h3 : 3∣h) (he : Nat.ModEq 3 d.val a.val) : False := by
    apply good h3
    rw [reduce_val,reduce_val]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 he
  obtain ⟨ra,hra⟩ := encode_project (by omega : 0<h) A
  obtain ⟨cb,hcb⟩ := encode_project (by omega : 0<h) C
  have hm := OddSlopeCRT.primitive_nondegenerate_two_hole hh hp atThree
    (A:=a.val) (D:=d.val) (by simpa only [ZMod.natCast_zmod_val] using ha)
    (by simpa only [ZMod.natCast_zmod_val] using hd)
    (by simpa only [ZMod.natCast_zmod_val] using had) false ra false cb
  have H := residue_matching (encode_lt (by omega : 0<h) false)
    (encode_lt (ZMod.val_lt a) ra) (encode_lt (by omega : 0<h) false)
    (encode_lt (ZMod.val_lt d) cb) (by simpa only [ZMod.natCast_zmod_val] using hm)
  simpa [encode] using
    (show Matching (·+·) (encode h 0 false : ZMod (2*h)) A (encode h 0 false : ZMod (2*h)) C by
      rwa [hra,hcb] at H)

/-- No gap condition beyond both projected endpoints being nonzero,
unequal, nonopposite and jointly primitive. -/
theorem primitive_distinct {h : Nat} (hh : h%2=1) (A C : ZMod (2*h))
    (primitive : JointPrimitive (project h A) (project h C))
    (ha : project h A≠0) (hd : project h C≠0)
    (hdistinct : project h A≠project h C) (had : project h A+project h C≠0) :
    Matching (·+·) 0 A 0 C := by
  rcases either_orientation primitive with H | H
  · exact oriented_case hh A C primitive H ha hd had
  · apply flip_projected_column
    apply oriented_case hh A (-C)
    · simpa only [map_neg] using neg_primitive primitive
    · simpa only [map_neg] using H
    · exact ha
    · rw [map_neg]
      exact neg_ne_zero.mpr hd
    · simpa only [map_neg,← sub_eq_add_neg,sub_ne_zero] using hdistinct

#print axioms either_orientation
#print axioms primitive_distinct

end DensePrime.OddPrimitiveTwoHole
