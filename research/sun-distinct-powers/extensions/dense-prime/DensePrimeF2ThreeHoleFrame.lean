import DensePrimeF2SmallHoles
import Mathlib.Logic.Equiv.Basic

/-! Explicit coordinate normalizations for the three-hole construction.
Only transvections and permutations of coordinates are used. -/
namespace DensePrime.F2ThreeHole

open DensePrime.F2SmallHoles

/-- The basis vector at natural coordinate k (zero if k is out of range). -/
def unitAt {d : Nat} (k : Nat) : Vec d := fun i => if i.val = k then 1 else 0

def Additive {d : Nat} (e : Vec d ≃ Vec d) : Prop :=
  ∀ x y, e (x+y) = e x + e y

theorem twice {d : Nat} (x : Vec d) : x+x=0 := by
  funext i
  change x i + x i = 0
  have ht : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

theorem neg_vec {d : Nat} (x : Vec d) : -x=x := by
  apply add_left_cancel (a := x)
  rw [add_neg_cancel, twice]

theorem zmod_two_cases (z : ZMod 2) : z=0 ∨ z=1 :=
  (by decide : ∀ a : ZMod 2, a=0 ∨ a=1) z

theorem maps_zero {d : Nat} (e : Vec d ≃ Vec d) (he : Additive e) : e 0=0 := by
  have hh : e 0 + 0 = e 0 + e 0 := by simpa only [add_zero] using he 0 0
  exact (add_left_cancel hh).symm

theorem add_trans {d : Nat} {e f : Vec d ≃ Vec d} (he : Additive e) (hf : Additive f) :
    Additive (e.trans f) := by
  intro x y
  change f (e (x+y)) = f (e x) + f (e y)
  rw [he,hf]

private def clear {d : Nat} (i : Fin (d+2)) (a x : Vec d) : Vec d :=
  fun j => if j=i then x j else x j+x i*a j

private theorem clear_add {d : Nat} (i : Fin (d+2)) (a x y : Vec d) :
    clear i a (x+y) = clear i a x + clear i a y := by
  funext j
  by_cases h : j=i
  · simp [clear,h]
  · simp only [clear,h,if_false,Pi.add_apply,add_mul]
    abel

private theorem clear_invol {d : Nat} (i : Fin (d+2)) (a : Vec d) :
    Function.Involutive (clear i a) := by
  intro x
  funext j
  by_cases h : j=i
  · simp [clear,h]
  · change (if j=i then clear i a x j else clear i a x j+clear i a x i*a j)=x j
    have h2 : ∀ z : ZMod 2, z+z=0 := by decide
    simp [clear,h,add_assoc,h2]

private def clearEquiv {d : Nat} (i : Fin (d+2)) (a : Vec d) : Vec d ≃ Vec d :=
  ⟨clear i a,clear i a,clear_invol i a,clear_invol i a⟩

private theorem clear_self {d : Nat} {i : Fin (d+2)} {x : Vec d} (hx : x i=1) :
    clear i x x = unitAt i.val := by
  funext j
  have h2 : ∀ z : ZMod 2, z+z=0 := by decide
  by_cases h : j=i
  · simp [clear,unitAt,h,hx]
  · have h' : j.val≠i.val := fun he => h (Fin.ext he)
    simp [clear,unitAt,h,h',hx,h2]

private theorem clear_fixed {d : Nat} {i : Fin (d+2)} (a x : Vec d) (hx : x i=0) :
    clear i a x=x := by
  funext j
  simp [clear,hx]

private def coordPerm {d : Nat} (p : Equiv.Perm (Fin (d+2))) : Vec d ≃ Vec d where
  toFun x j := x (p j)
  invFun x j := x (p.symm j)
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private theorem coordPerm_unit {d : Nat} (p : Equiv.Perm (Fin (d+2))) (j : Fin (d+2)) :
    coordPerm p (unitAt (p j).val) = unitAt j.val := by
  funext k
  change (if (p k).val=(p j).val then (1 : ZMod 2) else 0) =
      if k.val=j.val then 1 else 0
  have he : (p k).val=(p j).val ↔ k.val=j.val := by
    constructor
    · intro h
      exact congrArg Fin.val (p.injective (Fin.ext h))
    · intro h
      exact congrArg (fun u => (p u).val) (Fin.ext h)
  simp only [he]

/-- If a vector has a nonzero coordinate at or after k, put it at e_k by an
additive equivalence fixing all preceding basis vectors. -/
theorem nextPivot {d k : Nat} (hk : k<d+2) (x : Vec d)
    (hx : ∃ j : Fin (d+2), k ≤ j.val ∧ x j=1) :
    ∃ e : Vec d ≃ Vec d, Additive e ∧ e x=unitAt k ∧
      ∀ m, m<k → e (unitAt m)=unitAt m := by
  obtain ⟨j,hj,hx⟩ := hx
  let i : Fin (d+2) := ⟨k,hk⟩
  let p := Equiv.swap i j
  let e := (clearEquiv j x).trans (coordPerm p)
  have hp : p i=j := by simp [p]
  have he : Additive e :=
    add_trans (clear_add j x) (fun _ _ => rfl)
  refine ⟨e,he,?_,?_⟩
  · change coordPerm p (clear j x x) = unitAt i.val
    rw [clear_self hx, ← hp]
    exact coordPerm_unit p i
  · intro m hm
    let l : Fin (d+2) := ⟨m,by omega⟩
    have hli : l≠i := by
      intro h
      have h' := congrArg Fin.val h
      change m=k at h'
      omega
    have hlj : l≠j := by
      intro h
      have h' := congrArg Fin.val h
      change m=j.val at h'
      omega
    have hpl : p l=l := Equiv.swap_apply_of_ne_of_ne hli hlj
    have hz : (unitAt (d:=d) m) j=0 := by
      have hn : j.val≠m := by omega
      simp [unitAt,hn]
    change coordPerm p (clear j x (unitAt m)) = unitAt l.val
    rw [clear_fixed x (unitAt m) hz]
    have h := coordPerm_unit p l
    rw [hpl] at h
    exact h

/-- The span of two binary vectors as a four-entry predicate. -/
def Plane {d : Nat} (a b x : Vec d) : Prop :=
  x=0 ∨ x=a ∨ x=b ∨ x=a+b

/-- The span with its origin omitted. -/
def Holes {d : Nat} (a b x : Vec d) : Prop := x=a ∨ x=b ∨ x=a+b

theorem plane_zero {d : Nat} (a b : Vec d) : Plane a b 0 := Or.inl rfl

theorem plane_holes {d : Nat} {a b x : Vec d} :
    Plane a b x ↔ x=0 ∨ Holes a b x := Iff.rfl

theorem map_plane {d : Nat} {e : Vec d ≃ Vec d} (he : Additive e) (a b x : Vec d) :
    Plane (e a) (e b) (e x) ↔ Plane a b x := by
  have hz : e x=0 ↔ x=0 :=
    ⟨fun h => e.injective (h.trans (maps_zero e he).symm),
     fun h => (congrArg e h).trans (maps_zero e he)⟩
  have hs : e x=e a+e b ↔ x=a+b :=
    ⟨fun h => e.injective (h.trans (he a b).symm),
     fun h => (congrArg e h).trans (he a b)⟩
  exact or_congr hz (or_congr e.injective.eq_iff (or_congr e.injective.eq_iff hs))

theorem map_holes {d : Nat} {e : Vec d ≃ Vec d} (he : Additive e) (a b x : Vec d) :
    Holes (e a) (e b) (e x) ↔ Holes a b x := by
  have hs : e x=e a+e b ↔ x=a+b :=
    ⟨fun h => e.injective (h.trans (he a b).symm),
     fun h => (congrArg e h).trans (he a b)⟩
  exact or_congr e.injective.eq_iff (or_congr e.injective.eq_iff hs)

theorem pivot_exists {d k : Nat} {x : Vec d}
    (h : ¬∀ i : Fin (d+2), k ≤ i.val → x i=0) :
    ∃ j : Fin (d+2), k ≤ j.val ∧ x j=1 := by
  classical
  by_contra hn
  apply h
  intro i hi
  rcases zmod_two_cases (x i) with hz|ho
  · exact hz
  · exact (hn ⟨i,hi,ho⟩).elim

private theorem unit_decomp_two {d : Nat} {x : Vec d}
    (hx : ∀ i : Fin (d+2), 2 ≤ i.val → x i=0) :
    ∃ a b : ZMod 2, x = fun i => a*unitAt 0 i+b*unitAt 1 i := by
  let i₀ : Fin (d+2) := ⟨0,by omega⟩
  let i₁ : Fin (d+2) := ⟨1,by omega⟩
  refine ⟨x i₀,x i₁,?_⟩
  funext i
  by_cases h0 : i.val=0
  · have e : i=i₀ := Fin.ext h0
    simp [unitAt,h0,e,i₀]
  · by_cases h1 : i.val=1
    · have e : i=i₁ := Fin.ext h1
      simp [unitAt,h0,h1,e,i₁]
    · simp [unitAt,h0,h1,hx i (by omega)]

theorem supported_two {d : Nat} {x : Vec d}
    (hx : ∀ i : Fin (d+2), 2 ≤ i.val → x i=0) :
    Plane (unitAt 0) (unitAt 1) x := by
  obtain ⟨a,b,e⟩ := unit_decomp_two hx
  rcases zmod_two_cases a with ha|ha <;> rcases zmod_two_cases b with hb|hb <;>
    rw [ha,hb] at e
  · exact Or.inl (by change x = fun _ => 0; simpa only [zero_mul,zero_add] using e)
  · exact Or.inr (Or.inr (Or.inl (by simpa using e)))
  · exact Or.inr (Or.inl (by simpa using e))
  · exact Or.inr (Or.inr (Or.inr (by
      change x = fun i => unitAt 0 i + unitAt 1 i
      simpa only [one_mul] using e)))

theorem supported_three {d : Nat} (hd : 2<d+2) {x : Vec d}
    (hx : ∀ i : Fin (d+2), 3 ≤ i.val → x i=0) :
    Plane (unitAt 0) (unitAt 1) x ∨ Plane (unitAt 0) (unitAt 1) (x+unitAt 2) := by
  let j : Fin (d+2) := ⟨2,hd⟩
  rcases zmod_two_cases (x j) with hz|ho
  · left
    apply supported_two
    intro i hi
    by_cases h : i.val=2
    · have h' : i=j := Fin.ext h
      rw [h']
      exact hz
    · exact hx i (by omega)
  · right
    apply supported_two
    intro i hi
    by_cases h : i.val=2
    · have h' : i=j := Fin.ext h
      change x i + unitAt 2 i=0
      rw [h']
      change x j + (if j.val=2 then (1:ZMod 2) else 0)=0
      rw [ho,if_pos (show j.val=2 from rfl)] <;> decide
    · change x i + unitAt 2 i=0
      simp [unitAt,h,hx i (by omega)]


theorem normalizePair {d : Nat} (a b : Vec d) (ha : a≠0)
    (hb : b≠0) (hab : a≠b) :
    ∃ e : Vec d ≃ Vec d, Additive e ∧ e a=unitAt 0 ∧ e b=unitAt 1 := by
  have h : ¬∀ i : Fin (d+2), 0 ≤ i.val → a i=0 := by
    intro H
    exact ha (funext (fun i => H i (Nat.zero_le _)))
  obtain ⟨e,he,hea,_⟩ := nextPivot (k:=0) (by omega) a (pivot_exists h)
  have hb' : ¬∀ i : Fin (d+2), 1 ≤ i.val → e b i=0 := by
    intro hh
    let j : Fin (d+2) := ⟨0,by omega⟩
    rcases zmod_two_cases (e b j) with h0|h1
    · apply hb
      apply e.injective
      rw [maps_zero e he]
      funext i
      change e b i=0
      by_cases h : i.val=0
      · exact (congrArg (e b) (Fin.ext h : i=j)).trans h0
      · exact hh i (by omega)
    · apply hab
      apply e.injective
      rw [hea]
      symm
      funext i
      by_cases h : i.val=0
      · change e b i=(if i.val=0 then (1:ZMod 2) else 0)
        rw [if_pos h]
        exact (congrArg (e b) (Fin.ext h : i=j)).trans h1
      · simp [unitAt,h,hh i (by omega)]
  obtain ⟨f,hf,hfb,hfix⟩ := nextPivot (k:=1) (by omega) (e b) (pivot_exists hb')
  exact ⟨e.trans f,add_trans he hf,by change f (e a)=unitAt 0; rw [hea,hfix 0 (by omega)],hfb⟩

theorem normalizeThree {d : Nat} (hd : 2<d+2)
    (a b c : Vec d) (ha : a≠0) (hb : b≠0) (hab : a≠b) (hc : ¬Plane a b c) :
    ∃ e : Vec d ≃ Vec d, Additive e ∧ e a=unitAt 0 ∧ e b=unitAt 1 ∧ e c=unitAt 2 := by
  obtain ⟨e,he,hea,heb⟩ := normalizePair a b ha hb hab
  have H : ¬∀ i : Fin (d+2), 2 ≤ i.val → e c i=0 := by
    intro supp
    apply hc
    apply (map_plane he a b c).mp
    rw [hea,heb]
    exact supported_two supp
  obtain ⟨f,hf,hfc,hfix⟩ := nextPivot hd (e c) (pivot_exists H)
  exact ⟨e.trans f,add_trans he hf,
    by change f (e a)=unitAt 0; rw [hea,hfix 0 (by omega)],
    by change f (e b)=unitAt 1; rw [heb,hfix 1 (by omega)],hfc⟩

theorem normalizeFour {d : Nat} (hd : 3<d+2)
    (a b c u : Vec d) (ha : a≠0) (hb : b≠0) (hab : a≠b)
    (hc : ¬Plane a b c) (hu : ¬Plane a b u) (huc : ¬Plane a b (u+c)) :
    ∃ e : Vec d ≃ Vec d, Additive e ∧ e a=unitAt 0 ∧ e b=unitAt 1 ∧
      e c=unitAt 2 ∧ e u=unitAt 3 := by
  obtain ⟨e,he,hea,heb,hec⟩ := normalizeThree (by omega) a b c ha hb hab hc
  have H : ¬∀ i : Fin (d+2), 3 ≤ i.val → e u i=0 := by
    intro supp
    rcases supported_three (by omega) supp with h1|h2
    · apply hu
      apply (map_plane he a b u).mp
      simpa only [hea,heb] using h1
    · apply huc
      apply (map_plane he a b (u+c)).mp
      simpa only [hea,heb,he u c,hec] using h2
  obtain ⟨f,hf,hfu,hfix⟩ := nextPivot hd (e u) (pivot_exists H)
  exact ⟨e.trans f,add_trans he hf,
    by change f (e a)=unitAt 0; rw [hea,hfix 0 (by omega)],
    by change f (e b)=unitAt 1; rw [heb,hfix 1 (by omega)],
    by change f (e c)=unitAt 2; rw [hec,hfix 2 (by omega)],hfu⟩

#print axioms normalizePair
#print axioms normalizeThree
#print axioms normalizeFour

end DensePrime.F2ThreeHole
