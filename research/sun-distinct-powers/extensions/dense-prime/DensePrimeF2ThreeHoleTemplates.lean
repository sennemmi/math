import DensePrimeF2ThreeHoleFrame
import Mathlib.Data.Fintype.Pi

/-! Rainbow templates in binary vector spaces and the exceptional cube. -/
namespace DensePrime.F2ThreeHole

open DensePrime.F2SmallHoles

/-- The excluded row and column predicates are transported by an ambient
permutation; rainbow is required only on the remaining rows. -/
def CanMatch {d : Nat} (R C : Vec d → Prop) : Prop :=
  ∃ e : Vec d ≃ Vec d, (∀ x, C (e x) ↔ R x) ∧
    ∀ x y, ¬R x → ¬R y → x+e x=y+e y → x=y

theorem addTemplate {d : Nat} (e : Vec d ≃ Vec d) (he : Additive e)
    (hp : Function.Injective (fun x => x+e x))
    (a b c u : Vec d) (ha : e a=c) (hb : e b=u) :
    CanMatch (Holes a b) (Holes c u) := by
  refine ⟨e,?_,fun x y _ _ eq => hp eq⟩
  intro x
  simpa only [ha,hb] using map_holes he a b x

/-- Simultaneous additive changes of coordinates preserve colours. -/
theorem conjugate {d : Nat} {R C R' C' : Vec d → Prop}
    (e : Vec d ≃ Vec d) (he : Additive e)
    (r : ∀ x, R' (e x) ↔ R x) (c : ∀ x, C' (e x) ↔ C x)
    (h : CanMatch R' C') : CanMatch R C := by
  obtain ⟨f,hf,hcolour⟩ := h
  let g := (e.trans f).trans e.symm
  have hg (x : Vec d) : e (g x)=f (e x) := by simp [g]
  refine ⟨g,?_,?_⟩
  · intro x
    rw [← c (g x), hg, hf, r]
  · intro x y hx hy hxy
    apply e.injective
    apply hcolour
    · exact fun hh => hx ((r x).mp hh)
    · exact fun hh => hy ((r y).mp hh)
    · have H := congrArg e hxy
      change e (x+g x)=e (y+g y) at H
      rw [he x (g x),he y (g y),hg x,hg y] at H
      exact H

private theorem T_add_local {d : Nat} (x y : Vec d) : T (x+y)=T x+T y := by
  funext i
  by_cases h0 : i.val=0 <;> by_cases h1 : i.val=1 <;>
    simp [T,h0,h1,Pi.add_apply] <;> abel

private noncomputable def companion (d : Nat) : Vec d ≃ Vec d :=
  Equiv.ofBijective (T (d:=d)) (both_bijective d).1

private theorem companion_add (d : Nat) : Additive (companion d) := T_add_local

private theorem companion_rainbow (d : Nat) :
    Function.Injective (fun x => x+companion d x) := colour_injective d

private theorem T_shift {d k : Nat} (h : k+1<d+2) :
    T (unitAt (d:=d) k)=unitAt (k+1) := by
  funext i
  have hk : d+1≠k := by omega
  by_cases h0 : i.val=0
  · simp only [T,h0,if_true,unitAt]
    change (if d+1=k then (1 : ZMod 2) else 0) =
      (if 0=k+1 then 1 else 0)
    simp [hk]
  · by_cases h1 : i.val=1
    · simp only [T,h0,h1,if_false,if_true,unitAt]
      change (if 0=k then (1 : ZMod 2) else 0) +
        (if d+1=k then 1 else 0) = if 1=k+1 then 1 else 0
      have hi : 1=k+1 ↔ 0=k := by omega
      simp [hk,hi,eq_comm]
    · simp only [T,h0,h1,if_false,unitAt]
      change (if i.val-1=k then (1 : ZMod 2) else 0) =
        if i.val=k+1 then 1 else 0
      have hi : i.val-1=k ↔ i.val=k+1 := by omega
      simp [hi]

private theorem two_last :
    companion 0 (unitAt 1) = unitAt 0+unitAt 1 := by
  funext i
  have hi : i.val<2 := i.isLt
  by_cases h : i.val=0
  · have hh : i.val≠1 := by omega
    simp [companion,T,unitAt,h,hh,Pi.add_apply] <;> decide
  · have hh : i.val=1 := by omega
    simp [companion,T,unitAt,h,hh,Pi.add_apply] <;> decide

theorem standard_overlap {d : Nat} (hd : 2<d+2) :
    CanMatch (Holes (unitAt (d:=d) 0) (unitAt 1)) (Holes (unitAt 1) (unitAt 2)) :=
  addTemplate (companion d) (companion_add d) (companion_rainbow d) _ _ _ _
    (T_shift (by omega)) (T_shift hd)

private theorem two_step_colour {d : Nat} (x : Vec d) :
    colour (colour x) = x+T (T x) := by
  change (x+T x)+T (x+T x)=x+T (T x)
  rw [T_add_local]
  calc
    (x+T x)+(T x+T (T x)) = x+(T x+T x)+T (T x) := by abel
    _ = _ := by rw [twice,add_zero]

theorem standard_disjoint {d : Nat} (hd : 3<d+2) :
    CanMatch (Holes (unitAt (d:=d) 0) (unitAt 1)) (Holes (unitAt 2) (unitAt 3)) := by
  let e := (companion d).trans (companion d)
  have hp : Function.Injective (fun x => x+e x) := by
    intro x y h
    apply colour_injective d
    apply colour_injective d
    change colour (colour x)=colour (colour y)
    rw [two_step_colour,two_step_colour]
    exact h
  refine addTemplate e (add_trans (companion_add d) (companion_add d)) hp _ _ _ _ ?_ ?_
  · change T (T (unitAt 0)) = unitAt 2
    rw [T_shift (d:=d) (k:=0) (by omega), T_shift (d:=d) (k:=1) (by omega)]
  · change T (T (unitAt 1)) = unitAt 3
    rw [T_shift (d:=d) (k:=1) (by omega), T_shift (d:=d) (k:=2) hd]

private def headIdx {d : Nat} (i : Fin 2) : Fin ((d+2)+2) :=
  ⟨i.val,by have := i.isLt; omega⟩

private def tailIdx {d : Nat} (i : Fin (d+2)) : Fin ((d+2)+2) :=
  ⟨i.val+2,by have := i.isLt; omega⟩

private def unpack {d : Nat} (x : Vec 0 × Vec d) (i : Fin ((d+2)+2)) : ZMod 2 :=
  if h : i.val<2 then x.1 ⟨i.val,h⟩
  else x.2 ⟨i.val-2,by have := i.isLt; omega⟩

private def splitCoord (d : Nat) : Vec (d+2) ≃ Vec 0 × Vec d where
  toFun x := (fun i => x (headIdx i),fun i => x (tailIdx i))
  invFun := unpack
  left_inv x := by
    funext i
    change unpack (fun j => x (headIdx j),fun j => x (tailIdx j)) i=x i
    by_cases hi : i.val < 2
    · rw [unpack,dif_pos hi] <;> rfl
    · have h : tailIdx (d:=d) ⟨i.val-2,by have := i.isLt; omega⟩=i := by
        apply Fin.ext
        change i.val-2+2=i.val
        omega
      rw [unpack,dif_neg hi]
      exact congrArg x h
  right_inv x := by
    apply Prod.ext
    · funext i
      change unpack x (headIdx i)=x.1 i
      have hi : (headIdx (d:=d) i).val<2 := i.isLt
      rw [unpack,dif_pos hi]
      apply congrArg x.1
      apply Fin.ext
      rfl
    · funext i
      change unpack x (tailIdx i)=x.2 i
      have hi : ¬(tailIdx (d:=d) i).val<2 := by
        change ¬i.val+2<2
        omega
      have h : (⟨i.val+2-2,by have := i.isLt; omega⟩ : Fin (d+2)) = i := by
        apply Fin.ext
        change i.val+2-2=i.val
        omega
      rw [unpack,dif_neg hi] <;> exact congrArg x.2 h

private theorem split_add (d : Nat) (x y : Vec (d+2)) :
    splitCoord d (x+y)=splitCoord d x+splitCoord d y := rfl

private theorem split_unit (d k : Nat) (hk : k<2) :
    splitCoord d (unitAt k)=(unitAt (d:=0) k,0) := by
  apply Prod.ext
  · rfl
  · funext i
    change (if i.val+2=k then (1:ZMod 2) else 0)=0
    have hi : i.val+2≠k := by omega
    simp [hi]

private noncomputable def pairCompanion (d : Nat) : (Vec 0 × Vec d) ≃ Vec 0 × Vec d :=
  Equiv.prodCongr (companion 0) (companion d)

private theorem pairCompanion_add (d : Nat) (x y : Vec 0 × Vec d) :
    pairCompanion d (x+y) = pairCompanion d x + pairCompanion d y := by
  apply Prod.ext
  · exact companion_add 0 x.1 y.1
  · exact companion_add d x.2 y.2

private theorem pairCompanion_rain (d : Nat) :
    Function.Injective (fun x => x+pairCompanion d x) := by
  intro x y eq
  exact Prod.ext (companion_rainbow 0 (congrArg Prod.fst eq))
    (companion_rainbow d (congrArg Prod.snd eq))

theorem standard_same_large (d : Nat) :
    CanMatch (Holes (unitAt (d:=d+2) 0) (unitAt 1)) (Holes (unitAt 1) (unitAt 0+unitAt 1)) := by
  let s := splitCoord d
  let e := (s.trans (pairCompanion d)).trans s.symm
  have h (x : Vec (d+2)) : s (e x)=pairCompanion d (s x) := by simp [s,e]
  have hs (x y : Vec (d+2)) : s (x+y)=s x+s y := split_add d x y
  have he : Additive e := by
    intro x y
    apply s.injective
    simp only [h,hs,pairCompanion_add]
  have hr : Function.Injective (fun x => x+e x) := by
    intro x y eq
    apply s.injective
    apply pairCompanion_rain d
    have h' := congrArg s eq
    change splitCoord d (x+e x)=splitCoord d (y+e y) at h'
    rw [split_add,split_add,show splitCoord d (e x)=pairCompanion d (s x) from h x,
      show splitCoord d (e y)=pairCompanion d (s y) from h y] at h'
    exact h'
  refine addTemplate e he hr _ _ _ _ ?_ ?_
  · apply s.injective
    rw [h]
    change pairCompanion d (splitCoord d (unitAt 0))=splitCoord d (unitAt 1)
    rw [split_unit d 0 (by omega),split_unit d 1 (by omega)]
    exact Prod.ext (T_shift (d:=0) (k:=0) (by omega))
      (maps_zero (companion d) (companion_add d))
  · apply s.injective
    rw [h]
    change pairCompanion d (splitCoord d (unitAt 1))=splitCoord d (unitAt 0+unitAt 1)
    rw [split_add,split_unit d 0 (by omega),split_unit d 1 (by omega)]
    apply Prod.ext
    · exact two_last
    · change companion d 0 = 0+0
      simpa only [add_zero] using maps_zero (companion d) (companion_add d)

theorem standard_same_two :
    CanMatch (Holes (unitAt (d:=0) 0) (unitAt 1)) (Holes (unitAt 1) (unitAt 0+unitAt 1)) :=
  addTemplate (companion 0) (companion_add 0) (companion_rainbow 0) _ _ _ _
    (T_shift (d:=0) (k:=0) (by omega)) two_last

private def bits (a b c : ZMod 2) : Vec 1 := fun i =>
  if i.val=0 then a else if i.val=1 then b else c

/-- Use coordinate equality for the finite kernel computation. -/
private def cubeDecEq (x y : Vec 1) : Decidable (x=y) :=
  if h : x 0=y 0 ∧ x 1=y 1 ∧ x 2=y 2 then
    isTrue (by
      funext i
      by_cases h0 : i.val=0
      · have e : i=0 := Fin.ext h0
        simpa only [e] using h.1
      · by_cases h1 : i.val=1
        · have e : i=1 := Fin.ext h1
          simpa only [e] using h.2.1
        · have h2 : i.val=2 := by have := i.isLt; omega
          have e : i=2 := Fin.ext h2
          simpa only [e] using h.2.2)
  else isFalse (fun eq => h ⟨congrFun eq 0,congrFun eq 1,congrFun eq 2⟩)

local instance : DecidableEq (Vec 1) := cubeDecEq

/-- On retained vectors the cube permutation sends 0→4→5→6→0 and 7→7. -/
private def cube (x : Vec 1) : Vec 1 :=
  if x=bits 0 0 0 then bits 0 0 1
  else if x=bits 0 0 1 then bits 1 0 1
  else if x=bits 1 0 1 then bits 0 1 1
  else if x=bits 0 1 1 then bits 0 0 0
  else x

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
theorem standard_same_three :
    CanMatch (Holes (unitAt (d:=1) 0) (unitAt 1)) (Holes (unitAt 0) (unitAt 1)) := by
  have hi : Function.Injective cube := by unfold Function.Injective; decide
  let e := Equiv.ofBijective cube ⟨hi,Finite.surjective_of_injective hi⟩
  refine ⟨e,?_,?_⟩
  · change ∀ x : Vec 1, Holes (unitAt 0) (unitAt 1) (cube x) ↔ Holes (unitAt 0) (unitAt 1) x
    unfold Holes
    decide
  · change ∀ x y : Vec 1, ¬Holes (unitAt 0) (unitAt 1) x → ¬Holes (unitAt 0) (unitAt 1) y →
       x+cube x=y+cube y → x=y
    unfold Holes
    decide

#print axioms standard_overlap
#print axioms standard_disjoint
#print axioms standard_same_two
#print axioms standard_same_three
#print axioms standard_same_large

end DensePrime.F2ThreeHole
