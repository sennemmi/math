import DensePrimeEvenModFourColours
import DensePrimeTriangleIncidence
import DensePrimeOddPathConnectivity

namespace DensePrime.EvenModFourResources

open DensePrime.EvenModFourColours DensePrime.IncidenceParity DensePrime.TriangleIncidence

abbrev Tri (a n r : Nat) := {e : Bool × Fin (H a n) // live a n r (e.1,e.2.val)}

def raw {a n r : Nat} (e : Tri a n r) : Bool × Nat := (e.val.1,e.val.2.val)
def ofRaw {a n r : Nat} (e : Bool × Nat) (he : live a n r e) : Tri a n r :=
  ⟨(e.1,⟨e.2,he.1⟩),he⟩
theorem raw_ofRaw {a n r : Nat} (e : Bool × Nat) (he : live a n r e) :
    raw (ofRaw e he) = e := by cases e; rfl

theorem raw_inj {a n r : Nat} : Function.Injective (@raw a n r) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun t : Bool × Nat => t.1) h
  · exact Fin.ext (congrArg (fun t : Bool × Nat => t.2) h)

private theorem params {a n r : Nat} (D : Data a n r) :
    a+2≤U a n ∧ U a n%2=a%2 ∧ U a n+1<H a n := by
  have ha := D.ha
  have hn := D.hn
  change a+2≤2*(a+n)-a ∧ (2*(a+n)-a)%2=a%2 ∧ 2*(a+n)-a+1<2*(a+n)
  omega

def ri {a n r : Nat} (e : Tri a n r) : Fin (H a n) := e.val.2

def ci {a n r : Nat} (D : Data a n r) (e : Tri a n r) : Fin (H a n) :=
  ⟨col a n (raw e), by
    obtain ⟨hu,hp,hL⟩ := params D
    have ha := D.ha
    have hn := D.hn
    unfold col
    split
    · exact EvenModFourPath.next_lt (by omega) (by omega) e.property.1
    · exact EvenModFourRotation.rotate_lt hu hp hL e.property.1⟩

def zi {a n r : Nat} (D : Data a n r) (e : Tri a n r) : Fin (H a n) :=
  ⟨label a n (raw e), Nat.mod_lt _ (by have := D.ha; change 0<2*(a+n); omega)⟩

theorem row_has {a n r : Nat} (x : Fin (H a n)) (b : Bool) :
    (if b then x.val≠0 else x.val≠r) ↔
      ∃ e : Tri a n r, (raw e).1=b ∧ ri e=x := by
  constructor
  · intro hx
    exact ⟨⟨(b,x),x.isLt,hx⟩,rfl,rfl⟩
  · rintro ⟨e,hb,hx⟩
    have h := e.property.2
    change (if (raw e).1 then (ri e).val≠0 else (ri e).val≠r) at h
    rwa [hb,hx] at h

theorem row_key {a n r : Nat} {e f : Tri a n r}
    (hb : (raw e).1=(raw f).1) (hx : ri e=ri f) : e=f :=
  raw_inj (Prod.ext hb (congrArg Fin.val hx))

theorem col_key {a n r : Nat} (D : Data a n r) {e f : Tri a n r}
    (hb : (raw e).1=(raw f).1) (hx : ci D e=ci D f) : e=f := by
  apply raw_inj
  apply Prod.ext hb
  have hc := congrArg Fin.val hx
  change col a n (raw e)=col a n (raw f) at hc
  have ha : 0<a := by have := D.ha; omega
  have hn : 0<n := by have := D.hn; omega
  unfold col at hc
  rw [hb] at hc
  cases hh : (raw f).1
  · simp only [hh,if_neg (by decide : ¬ (false = true))] at hc
    obtain ⟨hu,hp,hL⟩ := params D
    have hd := congrArg (EvenModFourRotation.undo a (U a n)) hc
    rwa [EvenModFourRotation.undo_rotate hu hp,EvenModFourRotation.undo_rotate hu hp] at hd
  · simp only [hh,if_true] at hc
    exact EvenModFourPath.injective ha hn e.property.1 f.property.1 hc

theorem col_has {a n r : Nat} (D : Data a n r) (y : Fin (H a n)) (b : Bool) :
    (if b then y.val≠2*a else y.val≠r) ↔
      ∃ e : Tri a n r, (raw e).1=b ∧ ci D e=y := by
  have ha : 0<a := by have := D.ha; omega
  have hn : 0<n := by have := D.hn; omega
  obtain ⟨hu,hp,hL⟩ := params D
  have rfix := EvenModFourRotation.rotate_outside D.outside
  cases b
  · change (y.val ≠ r) ↔ _
    constructor
    · intro hy
      let x := EvenModFourRotation.undo a (U a n) y.val
      have hx := EvenModFourRotation.undo_lt hu hp hL y.isLt
      have hxy : EvenModFourRotation.rotate a (U a n) x = y.val :=
        EvenModFourRotation.rotate_undo hu hp
      have hxr : x≠r := by intro h; rw [h,rfix] at hxy; exact hy hxy.symm
      let e : Tri a n r := ofRaw (false,x) (show live a n r (false,x) from ⟨hx,hxr⟩)
      exact ⟨e,rfl,Fin.ext hxy⟩
    · rintro ⟨e,he,hy⟩ h
      have hc := congrArg Fin.val hy
      change col a n (raw e)=y.val at hc
      simp only [col,he,if_neg (by decide : ¬ (false = true)),h] at hc
      have h' := congrArg (EvenModFourRotation.undo a (U a n)) (hc.trans rfix.symm)
      rw [EvenModFourRotation.undo_rotate hu hp,EvenModFourRotation.undo_rotate hu hp] at h'
      have hr := e.property.2
      change (if (raw e).1 then (raw e).2≠0 else (raw e).2≠r) at hr
      rw [he] at hr
      exact hr h'
  · change (y.val ≠ 2*a) ↔ _
    constructor
    · intro hy
      let x := EvenModFourPath.prev a n y.val
      have hx := EvenModFourPath.prev_lt ha hn y.isLt
      have hxy : EvenModFourPath.next a n x=y.val := EvenModFourPath.next_prev ha hn y.isLt
      have hx₀ : x≠0 := by
        intro h
        rw [h,EvenModFourPath.next_zero] at hxy
        exact hy hxy.symm
      let e : Tri a n r := ofRaw (true,x) (show live a n r (true,x) from ⟨hx,hx₀⟩)
      exact ⟨e,rfl,Fin.ext hxy⟩
    · rintro ⟨e,he,hy⟩ h
      have hc := congrArg Fin.val hy
      change col a n (raw e)=y.val at hc
      simp only [col,he,if_true,h] at hc
      have hp₀ := (EvenModFourPath.next_zero a n).symm
      have h' := EvenModFourPath.injective ha hn e.property.1
        (by change 0<2*(a+n); omega) (hc.trans hp₀)
      have hr := e.property.2
      change (if (raw e).1 then (raw e).2≠0 else (raw e).2≠r) at hr
      rw [he] at hr
      exact hr h'

abbrev LiveRows (a n r : Nat) := {x : Fin (H a n) // x.val≠0 ∨ x.val≠r}

def rkey {a n r : Nat} (e : Tri a n r) : LiveRows a n r :=
  ⟨ri e, by
    have h := e.property.2
    change (if (raw e).1 then (ri e).val≠0 else (ri e).val≠r) at h
    cases hh : (raw e).1
    · exact Or.inr (by simpa only [hh,if_neg (by decide : ¬ (false = true))] using h)
    · exact Or.inl (by simpa only [hh,if_true] using h)⟩

@[simp] theorem ri_value {a n r : Nat} (e : Tri a n r) :
    (ri e).val = (raw e).2 := rfl

@[simp] theorem ci_value {a n r : Nat} (D : Data a n r) (e : Tri a n r) :
    (ci D e).val = col a n (raw e) := rfl

@[simp] theorem zi_value {a n r : Nat} (D : Data a n r) (e : Tri a n r) :
    (zi D e).val = label a n (raw e) := rfl

abbrev DoubleColour (a n r : Nat) :=
  {z : Fin (H a n) // z.val ≠ 2*(r%(a+n)) ∧ z.val≠2*a}

abbrev Res (a n r : Nat) := LiveRows a n r ⊕ (Fin (H a n) ⊕ DoubleColour a n r)
abbrev Vert (a n r : Nat) := Option (Tri a n r ⊕ Res a n r)

def resource {a n r : Nat} (D : Data a n r)
    (s : Tri a n r × Fin 3) : Option (Res a n r) :=
  if s.2=0 then some (.inl (rkey s.1))
  else if s.2=1 then some (.inr (.inl (ci D s.1)))
  else if hz : (zi D s.1).val ≠ 2*(r%(a+n)) ∧ (zi D s.1).val≠2*a then
    some (.inr (.inr ⟨zi D s.1,hz⟩)) else none

abbrev Walk {a n r : Nat} (D : Data a n r)
    (x y : Vert a n r) : Prop := Reach left (right (resource D)) x y

def tn {a n r : Nat} (e : Tri a n r) : Vert a n r := some (.inl e)
def rn {a n r : Nat} (x : LiveRows a n r) : Vert a n r := some (.inr (.inl x))
def cn {a n r : Nat} (x : Fin (H a n)) : Vert a n r := some (.inr (.inr (.inl x)))
def zn {a n r : Nat} (x : DoubleColour a n r) : Vert a n r :=
  some (.inr (.inr (.inr x)))

theorem row {a n r : Nat} (D : Data a n r)
    (e : Tri a n r) : Walk D (tn e) (rn (rkey e)) := by
  simpa [tn,rn,left,right,resource] using
    (Reach.edge (e,0) : Reach left (right (resource D)) _ _)

theorem column {a n r : Nat} (D : Data a n r)
    (e : Tri a n r) : Walk D (tn e) (cn (ci D e)) := by
  simpa [tn,cn,left,right,resource,show (1:Fin 3)≠0 by decide] using
    (Reach.edge (e,1) : Reach left (right (resource D)) _ _)

theorem colour {a n r : Nat} (D : Data a n r) (e : Tri a n r)
    (hz : (zi D e).val ≠ 2*(r%(a+n)) ∧ (zi D e).val≠2*a) :
    Walk D (tn e) (zn ⟨zi D e,hz⟩) := by
  simpa [tn,zn,left,right,resource,-zi_value,hz,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide] using
    (Reach.edge (e,2) : Reach left (right (resource D)) _ _)

theorem free_colour {a n r : Nat} (D : Data a n r) (e : Tri a n r)
    (hz : (zi D e).val = 2*(r%(a+n)) ∨ (zi D e).val=2*a) : Walk D (tn e) none := by
  have hf : ¬ ((zi D e).val ≠ 2*(r%(a+n)) ∧ (zi D e).val≠2*a) :=
    fun hc => hz.elim hc.1 hc.2
  simpa [tn,left,right,resource,-zi_value,hf,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide] using
    (Reach.edge (e,2) : Reach left (right (resource D)) _ _)

theorem any_col {a n r : Nat} (D : Data a n r) (hrsep : r≠2*a)
    (y : Fin (H a n)) : ∃ e : Tri a n r, ci D e=y := by
  by_cases h : y.val=2*a
  · have hy : y.val≠r := by intro h'; exact hrsep (h'.symm.trans h)
    obtain ⟨e,_,he⟩ := (col_has D y false).mp hy
    exact ⟨e,he⟩
  · obtain ⟨e,_,he⟩ := (col_has D y true).mp h
    exact ⟨e,he⟩

#print axioms raw_inj
#print axioms col_has
#print axioms colour
#print axioms free_colour

end DensePrime.EvenModFourResources
