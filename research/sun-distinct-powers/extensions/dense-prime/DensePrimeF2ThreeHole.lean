import DensePrimeF2ThreeHoleTemplates

/-! Three missing rows and three missing columns in every elementary
2-group whose size exceeds three. Work on binary coordinates of dimension d+2. -/
namespace DensePrime.F2ThreeHole

open DensePrime.F2SmallHoles

private theorem sum_ne_zero {d : Nat} {a b : Vec d} (h : a≠b) : a+b≠0 :=
  fun e => h ((eq_neg_of_add_eq_zero_left e).trans (neg_vec b))

private theorem plus_left_twice {d : Nat} (a b : Vec d) : a+(a+b)=b := by
  rw [← add_assoc,twice,zero_add]

private theorem plus_right_twice {d : Nat} (a b : Vec d) : (a+b)+b=a := by
  rw [add_assoc,twice,add_zero]

private theorem swap_holes {d : Nat} (a b x : Vec d) :
    Holes a b x ↔ Holes b a x := by
  simp only [Holes,add_comm,or_left_comm,or_assoc]

private theorem orbit_holes {d : Nat} (a b x : Vec d) :
    Holes a (a+b) x ↔ Holes a b x := by
  simp only [Holes,plus_left_twice]
  exact or_congr Iff.rfl ⟨fun h => h.elim Or.inr Or.inl,fun h => h.elim Or.inr Or.inl⟩

private theorem orbit_holes₂ {d : Nat} (a b x : Vec d) :
    Holes b (a+b) x ↔ Holes a b x := by
  have h : b+(a+b)=a := by rw [add_comm a b,plus_left_twice]
  simp only [Holes,h,or_comm,or_left_comm,or_assoc]

private theorem hol_ne_zero {d : Nat} {a b w : Vec d}
    (ha : a≠0) (hb : b≠0) (hab : a≠b) (h : Holes a b w) : w≠0 := by
  rcases h with h|h|h
  · simpa only [h] using ha
  · simpa only [h] using hb
  · simpa only [h] using sum_ne_zero hab

private theorem reframe {d : Nat} {a b w : Vec d}
    (ha : a≠0) (hb : b≠0) (hab : a≠b) (hw : Holes a b w) :
    ∃ u, u≠0 ∧ u≠w ∧ ∀ x, Holes u w x ↔ Holes a b x := by
  rcases hw with hw|hw|hw
  · subst w
    exact ⟨b,hb,hab.symm,swap_holes b a⟩
  · subst w
    exact ⟨a,ha,hab,fun _ => Iff.rfl⟩
  · subst w
    refine ⟨a,ha,?_,orbit_holes a b⟩
    intro h
    have h' : a+0=a+b := by simpa only [add_zero] using h
    exact hb (add_left_cancel h').symm

private theorem enough_three {d : Nat} {a b c : Vec d}
    (ha : a≠0) (hb : b≠0) (hab : a≠b) (hc : ¬Plane a b c) :
    2<d+2 := by
  by_contra H
  obtain ⟨e,he,hea,heb⟩ := normalizePair a b ha hb hab
  apply hc
  apply (map_plane he a b c).mp
  rw [hea,heb]
  apply supported_two
  intro i hi
  have h' := i.isLt
  omega

private theorem enough_four {d : Nat} {a b c u : Vec d}
    (ha : a≠0) (hb : b≠0) (hab : a≠b)
    (hc : ¬Plane a b c) (hu : ¬Plane a b u) (huc : ¬Plane a b (u+c)) :
    3<d+2 := by
  have hd := enough_three ha hb hab hc
  by_contra H
  obtain ⟨e,he,hea,heb,hec⟩ := normalizeThree hd a b c ha hb hab hc
  have hs : ∀ i : Fin (d+2), 3 ≤ i.val → e u i=0 := by
    intro i hi
    have h := i.isLt
    omega
  rcases supported_three hd hs with h|h
  · apply hu
    apply (map_plane he a b u).mp
    simpa only [hea,heb] using h
  · apply huc
    apply (map_plane he a b (u+c)).mp
    simpa only [hea,heb,he u c,hec] using h

private theorem retarget {d : Nat} {R C D : Vec d → Prop} (h : CanMatch R C)
    (hh : ∀ x, D x ↔ C x) : CanMatch R D := by
  obtain ⟨e,he,hr⟩ := h
  exact ⟨e,fun x => (hh (e x)).trans (he x),hr⟩

private theorem same_standard (d : Nat) :
    CanMatch (Holes (unitAt (d:=d) 0) (unitAt 1)) (Holes (unitAt 0) (unitAt 1)) := by
  cases d with
  | zero =>
    apply retarget standard_same_two
    exact fun x => (orbit_holes₂ (unitAt 0) (unitAt 1) x).symm
  | succ d =>
    cases d with
    | zero => exact standard_same_three
    | succ d =>
      apply retarget (standard_same_large d)
      exact fun x => (orbit_holes₂ (unitAt 0) (unitAt 1) x).symm

private theorem same_planes {d : Nat} {a b c u : Vec d}
    (ha : a≠0) (hb : b≠0) (hab : a≠b)
    (heq : ∀ x, Holes c u x ↔ Holes a b x) :
    CanMatch (Holes a b) (Holes c u) := by
  obtain ⟨e,he,hea,heb⟩ := normalizePair a b ha hb hab
  have H (x : Vec d) :
      Holes (unitAt 0) (unitAt 1) (e x) ↔ Holes a b x := by
    simpa only [hea,heb] using map_holes he a b x
  exact conjugate e he H (fun x => (H x).trans ((heq x).symm)) (same_standard d)

/-- Every pair of planes, with their origins removed, admits the matching.
The intersection is either empty away from zero, a line, or the full plane. -/
theorem normalized_threeHole {d : Nat} (a b c u : Vec d)
    (ha : a≠0) (hb : b≠0) (hab : a≠b)
    (hc : c≠0) (hu : u≠0) (hcu : c≠u) :
    CanMatch (Holes a b) (Holes c u) := by
  classical
  by_cases h : ∃ w, Holes a b w ∧ Holes c u w
  · obtain ⟨w,hw,hcw⟩ := h
    have hw0 := hol_ne_zero ha hb hab hw
    obtain ⟨a',ha',haw,hR⟩ := reframe ha hb hab hw
    obtain ⟨c',hc',hcw,hC⟩ := reframe hc hu hcu hcw
    by_cases hs : Holes a' w c'
    · have hp (x : Vec d) : Holes c' w x ↔ Holes a' w x := by
        rcases hs with hs|hs|hs
        · rw [hs]
        · exact (hcw hs).elim
        · rw [hs]
          exact (swap_holes (a'+w) w x).trans (orbit_holes₂ a' w x)
      exact same_planes ha hb hab (fun x => ((hC x).symm.trans (hp x)).trans (hR x))
    · have hn : ¬Plane a' w c' := fun hp => hp.elim hc' hs
      have hd := enough_three ha' hw0 haw hn
      obtain ⟨e,he,hea,hew,hec⟩ := normalizeThree hd a' w c' ha' hw0 haw hn
      refine conjugate e he ?_ ?_ (standard_overlap hd)
      · intro x
        have H := map_holes he a' w x
        rw [hea,hew] at H
        exact H.trans (hR x)
      · intro x
        have H := map_holes he w c' x
        rw [hew,hec] at H
        exact H.trans ((swap_holes w c' x).trans (hC x))
  · have hP {x : Vec d} (hn : x≠0) (hx : Holes c u x) : ¬Plane a b x := by
      intro h'
      rcases h' with hz|hh
      · exact hn hz
      · exact h ⟨x,hh,hx⟩
    have hc' := hP hc (Or.inl rfl)
    have hu' := hP hu (Or.inr (Or.inl rfl))
    have huc' : ¬Plane a b (u+c) :=
      hP (sum_ne_zero hcu.symm) (Or.inr (Or.inr (add_comm u c)))
    have hd := enough_four ha hb hab hc' hu' huc'
    obtain ⟨e,he,hea,heb,hec,heu⟩ := normalizeFour hd a b c u ha hb hab hc' hu' huc'
    refine conjugate e he ?_ ?_ (standard_disjoint hd)
    · intro x
      simpa only [hea,heb] using map_holes he a b x
    · intro x
      simpa only [hec,heu] using map_holes he c u x

private def shift {d : Nat} (p : Vec d) : Vec d ≃ Vec d where
  toFun x := x+p
  invFun x := x+p
  left_inv x := plus_right_twice x p
  right_inv x := plus_right_twice x p

private theorem translate {d : Nat} {R C R' C' : Vec d → Prop}
    (a b : Vec d) (hr : ∀ x, R' (x+a) ↔ R x) (hc : ∀ x, C' (x+b) ↔ C x)
    (h : CanMatch R' C') : CanMatch R C := by
  obtain ⟨f,hf,hcolour⟩ := h
  let e := ((shift a).trans f).trans (shift b)
  have he (x : Vec d) : e x=f (x+a)+b := rfl
  refine ⟨e,?_,?_⟩
  · intro x
    rw [← hc (e x),he,plus_right_twice,hf,hr]
  · intro x y hx hy hxy
    apply add_right_cancel (b:=a)
    apply hcolour (x+a) (y+a)
    · exact fun h => hx ((hr x).mp h)
    · exact fun h => hy ((hr y).mp h)
    · have H (z : Vec d) : z+e z=(z+a)+f (z+a)+(a+b) := by
        rw [he]
        calc
          z+(f (z+a)+b) = (z+(a+a))+f (z+a)+b := by rw [twice,add_zero,add_assoc]
          _ = _ := by abel
      rw [H,H] at hxy
      exact add_right_cancel hxy

private theorem shift_holes {d : Nat} (a b c x : Vec d) :
    Holes (b+c) (a+c) (x+(a+b+c)) ↔ x=a ∨ x=b ∨ x=c := by
  have h1 : a+(a+b+c)=b+c := by
    calc _ = (a+a)+b+c := by abel
         _ = _ := by rw [twice,zero_add]
  have h2 : b+(a+b+c)=a+c := by
    calc _ = a+(b+b)+c := by abel
         _ = _ := by rw [twice,add_zero]
  have h3 : c+(a+b+c)=(b+c)+(a+c) := by abel
  have same (y z : Vec d) (h : y+(a+b+c)=z) :
      x+(a+b+c)=z ↔ x=y :=
    ⟨fun eq => add_right_cancel (eq.trans h.symm),fun eq => (congrArg (fun v => v+(a+b+c)) eq).trans h⟩
  exact or_congr (same _ _ h1) (or_congr (same _ _ h2) (same _ _ h3))

private theorem shift_hole_diff {d : Nat} (a b c : Vec d) (hab : a≠b) :
    b+c≠a+c := fun h => hab (add_right_cancel h).symm

/-- Every three distinct prescribed row holes and three distinct column
holes have a rainbow perfect matching in an elementary 2-group of
dimension d+2. -/
theorem threeHole {d : Nat} (a₀ a₁ a₂ b₀ b₁ b₂ : Vec d)
    (ha01 : a₀≠a₁) (ha02 : a₀≠a₂) (ha12 : a₁≠a₂)
    (hb01 : b₀≠b₁) (hb02 : b₀≠b₂) (hb12 : b₁≠b₂) :
    ∃ f : {x : Vec d // x≠a₀ ∧ x≠a₁ ∧ x≠a₂} → {x : Vec d // x≠b₀ ∧ x≠b₁ ∧ x≠b₂},
      Function.Bijective f ∧ Function.Injective (fun x => x.val + (f x).val) := by
  have hz := normalized_threeHole (a₁+a₂) (a₀+a₂) (b₁+b₂) (b₀+b₂)
    (sum_ne_zero ha12) (sum_ne_zero ha02) (shift_hole_diff _ _ _ ha01)
    (sum_ne_zero hb12) (sum_ne_zero hb02) (shift_hole_diff _ _ _ hb01)
  obtain ⟨e,hee,her⟩ := translate (a₀+a₁+a₂) (b₀+b₁+b₂)
    (shift_holes a₀ a₁ a₂) (shift_holes b₀ b₁ b₂) hz
  have hflip (x : Vec d) :
      (e x≠b₀ ∧ e x≠b₁ ∧ e x≠b₂) ↔ (x≠a₀ ∧ x≠a₁ ∧ x≠a₂) := by
    simpa only [not_or] using not_congr (hee x)
  let f : {x : Vec d // x≠a₀ ∧ x≠a₁ ∧ x≠a₂} → {x : Vec d // x≠b₀ ∧ x≠b₁ ∧ x≠b₂} :=
    fun x => ⟨e x.val,(hflip x.val).mpr x.property⟩
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x y eq
    exact Subtype.ext (e.injective (congrArg Subtype.val eq))
  · intro y
    obtain ⟨x,hx⟩ := e.surjective y.val
    have hh : (e x≠b₀ ∧ e x≠b₁ ∧ e x≠b₂) := by simpa only [hx] using y.property
    exact ⟨⟨x,(hflip x).mp hh⟩,Subtype.ext hx⟩
  · intro x y h
    have hx : ¬(x.val=a₀ ∨ x.val=a₁ ∨ x.val=a₂) := by simpa only [not_or] using x.property
    have hy : ¬(y.val=a₀ ∨ y.val=a₁ ∨ y.val=a₂) := by simpa only [not_or] using y.property
    exact Subtype.ext (her x.val y.val hx hy h)

/-- Coordinate form in every natural dimension; dimensions zero and one
cannot have three distinct holes. -/
theorem threeHoleAllDimensions {n : Nat}
    (a₀ a₁ a₂ b₀ b₁ b₂ : Fin n → ZMod 2)
    (ha01 : a₀≠a₁) (ha02 : a₀≠a₂) (ha12 : a₁≠a₂)
    (hb01 : b₀≠b₁) (hb02 : b₀≠b₂) (hb12 : b₁≠b₂) :
    ∃ f : {x : Fin n → ZMod 2 // x≠a₀ ∧ x≠a₁ ∧ x≠a₂} →
        {x : Fin n → ZMod 2 // x≠b₀ ∧ x≠b₁ ∧ x≠b₂},
      Function.Bijective f ∧ Function.Injective (fun x => x.val + (f x).val) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨d,rfl⟩ : ∃ d : Nat, n=d+2 := ⟨n-2,by omega⟩
    exact threeHole a₀ a₁ a₂ b₀ b₁ b₂ ha01 ha02 ha12 hb01 hb02 hb12
  · by_cases h0 : n=0
    · subst n
      exact (ha01 (funext fun i => Fin.elim0 i)).elim
    · have h1 : n=1 := by omega
      subst n
      have h (x y : Fin 1 → ZMod 2) (e : x 0=y 0) : x=y := by
        funext i
        have hi : i=0 := Fin.ext (by have := i.isLt; omega)
        simpa only [hi] using e
      have ne01 : a₀ 0≠a₁ 0 := fun e => ha01 (h _ _ e)
      have ne02 : a₀ 0≠a₂ 0 := fun e => ha02 (h _ _ e)
      have ne12 : a₁ 0≠a₂ 0 := fun e => ha12 (h _ _ e)
      rcases zmod_two_cases (a₀ 0) with ha|ha <;>
        rcases zmod_two_cases (a₁ 0) with hb|hb <;>
        rcases zmod_two_cases (a₂ 0) with hc|hc <;> simp_all

#print axioms normalized_threeHole
#print axioms threeHole
#print axioms threeHoleAllDimensions

end DensePrime.F2ThreeHole
