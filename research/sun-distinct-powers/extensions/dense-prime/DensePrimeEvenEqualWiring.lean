import DensePrimeEvenEqualColours
import DensePrimeTriangleIncidence
import DensePrimeOddPathConnectivity

/-! Exact triangles and connected row/column/colour resources for
the equal projected endpoints on an even base. -/
namespace DensePrime.EvenEqualWiring

open DensePrime.EvenEqualRotation DensePrime.EvenEqualColours
open DensePrime.IncidenceParity DensePrime.TriangleIncidence

abbrev Tri (m a : Nat) := {e : Bool × Fin (2*m) // Live m a (e.1,e.2.val)}
abbrev DoubleZ (m a : Nat) := {z : Fin (2*m) // z.val≠0 ∧ z.val≠2*a}
abbrev Res (m a : Nat) := Fin (2*m) ⊕ (Fin (2*m) ⊕ DoubleZ m a)
abbrev Vert (m a : Nat) := Option (Tri m a ⊕ Res m a)

def raw {m a : Nat} (e : Tri m a) : Bool × Nat := (e.val.1,e.val.2.val)

def ofRaw {m a : Nat} (e : Bool × Nat) (H : Live m a e) : Tri m a :=
  ⟨(e.1,⟨e.2,H.1⟩),H⟩

theorem raw_ofRaw {m a : Nat} (e : Bool × Nat) (H : Live m a e) :
    raw (ofRaw e H)=e := by rcases e with ⟨b,x⟩; rfl

theorem raw_inj {m a : Nat} : Function.Injective (@raw m a) := by
  intro e f h
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun t : Bool×Nat => t.1) h
  · exact Fin.ext (congrArg (fun t : Bool×Nat => t.2) h)

def ri {m a : Nat} (e : Tri m a) : Fin (2*m) := e.val.2

def ci {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a) : Fin (2*m) :=
  if e.val.1 then ⟨pc m a (ri e).val,pc_lt ha (ri e).isLt⟩
  else ⟨sigma m a (ri e).val,sigma_lt he ha (ri e).isLt⟩

theorem ci_value {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a) :
    (ci he ha e).val=if (raw e).1 then pc m a (raw e).2 else sigma m a (raw e).2 := by
  unfold ci raw ri
  split <;> rfl

def zi {m a : Nat} (e : Tri m a) : Fin (2*m) :=
  ⟨colour m a (raw e),Nat.mod_lt _ (by have := (ri e).isLt; omega)⟩

theorem zi_value {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a) :
    (zi e).val=((ri e).val+(ci he ha e).val)%(2*m) := by
  rw [ci_value]
  rfl

def resource {m a : Nat} (he : m%2=0) (ha : a<m) (s : Tri m a × Fin 3) :
    Option (Res m a) :=
  if s.2=0 then some (.inl (ri s.1))
  else if s.2=1 then some (.inr (.inl (ci he ha s.1)))
  else if H : (zi s.1).val≠0 ∧ (zi s.1).val≠2*a then
    some (.inr (.inr ⟨zi s.1,H⟩))
  else none

abbrev Walk {m a : Nat} (he : m%2=0) (ha : a<m) (x y : Vert m a) : Prop :=
  Reach left (right (resource he ha)) x y

private def tn {m a : Nat} (e : Tri m a) : Vert m a := some (.inl e)
private def rn {m a : Nat} (r : Fin (2*m)) : Vert m a := some (.inr (.inl r))
private def cn {m a : Nat} (c : Fin (2*m)) : Vert m a := some (.inr (.inr (.inl c)))
private def zn {m a : Nat} (z : DoubleZ m a) : Vert m a := some (.inr (.inr (.inr z)))

private theorem row_link {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a) :
    Walk he ha (tn e) (rn (ri e)) := by
  simpa [tn,rn,left,right,resource] using
    (Reach.edge (e,0) : Reach left (right (resource he ha)) _ _)

private theorem col_link {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a) :
    Walk he ha (tn e) (cn (ci he ha e)) := by
  simpa [tn,cn,left,right,resource,show (1:Fin 3)≠0 by decide] using
    (Reach.edge (e,1) : Reach left (right (resource he ha)) _ _)

private theorem colour_link {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a)
    (H : (zi e).val≠0 ∧ (zi e).val≠2*a) :
    Walk he ha (tn e) (zn ⟨zi e,H⟩) := by
  simpa [tn,zn,left,right,resource,H,show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide] using
    (Reach.edge (e,2) : Reach left (right (resource he ha)) _ _)

private theorem free_link {m a : Nat} (he : m%2=0) (ha : a<m) (e : Tri m a)
    (H : (zi e).val=0 ∨ (zi e).val=2*a) :
    Walk he ha (tn e) none := by
  have H' : ¬ ((zi e).val≠0 ∧ (zi e).val≠2*a) := fun h => H.elim h.1 h.2
  simpa [tn,left,right,resource,H',show (2:Fin 3)≠0 by decide,
    show (2:Fin 3)≠1 by decide] using
    (Reach.edge (e,2) : Reach left (right (resource he ha)) _ _)

/-- Each projected row has one triangle on each available layer. -/
theorem row_source {m a : Nat} (x : Fin (2*m)) :
    ∀ b : Bool, (if b then x.val≠a else x.val≠0) ↔
      ∃ e : Tri m a, (raw e).1=b ∧ ri e=x := by
  intro b
  constructor
  · intro h
    exact ⟨ofRaw (b,x.val) ⟨x.isLt,h⟩,rfl,Fin.ext rfl⟩
  · rintro ⟨e,hb,hx⟩
    have h := e.property.2
    have hx' := congrArg Fin.val hx
    change e.val.2.val=x.val at hx'
    have hb' : e.val.1=b := hb
    rwa [hb',hx'] at h

/-- The column inverses give one triangle on each available layer. -/
theorem col_source {m a : Nat} (hm : 4≤m) (he : m%2=0) (ha : 0<a) (ha' : a<m)
    (x : Fin (2*m)) (b : Bool) (hx : if b then x.val≠a else x.val≠0) :
    ∃ e : Tri m a, (raw e).1=b ∧ ci he ha' e=x := by
  cases b
  · change x.val≠0 at hx
    let y := sigmaInv m a x.val
    have hy : y<2*m := by dsimp [y,sigmaInv]; split_ifs <;> have := x.isLt <;> omega
    have eg : sigma m a y=x.val := sigma_sigmaInv hm he
    have hy₀ : y≠0 := by
      intro h
      rw [h,sigma_fixed_zero ha] at eg
      exact hx eg.symm
    let t : Tri m a := ofRaw (false,y) ⟨hy,hy₀⟩
    refine ⟨t,rfl,Fin.ext ?_⟩
    simp only [ci_value,t,raw_ofRaw]
    exact eg
  · change x.val≠a at hx
    let y := pr m a x.val
    have hy : y<2*m := by dsimp [y,pr]; split_ifs <;> have := x.isLt <;> omega
    have hy₀ : y≠a := by
      dsimp [y,pr]
      split_ifs <;> have := x.isLt <;> omega
    let t : Tri m a := ofRaw (true,y) ⟨hy,hy₀⟩
    refine ⟨t,rfl,Fin.ext ?_⟩
    simp only [ci_value,t,raw_ofRaw]
    exact pc_pr ha ha' x.isLt hx

theorem row_key {m a : Nat} {e f : Tri m a} (hb : (raw e).1=(raw f).1)
    (hr : ri e=ri f) : e=f :=
  raw_inj (Prod.ext hb (congrArg Fin.val hr))

theorem col_key {m a : Nat} (hm : 4≤m) (he : m%2=0) (ha : 0<a) (ha' : a<m)
    {e f : Tri m a} (hb : (raw e).1=(raw f).1) (hc : ci he ha' e=ci he ha' f) :
    e=f := by
  apply raw_inj
  apply Prod.ext hb
  have hc' := congrArg Fin.val hc
  rw [ci_value,ci_value,hb] at hc'
  cases h : (raw f).1
  · simp [h] at hc'
    have H := congrArg (sigmaInv m a) hc'
    rwa [sigmaInv_sigma hm he,sigmaInv_sigma hm he] at H
  · simp only [h,if_true] at hc'
    have H := congrArg (pr m a) hc'
    have hl : (raw e).2≠a := by
      have h' := e.property.2
      change (if (raw e).1 then (raw e).2≠a else (raw e).2≠0) at h'
      rwa [hb,h] at h'
    have hr : (raw f).2≠a := by
      have h' := f.property.2
      change (if (raw f).1 then (raw f).2≠a else (raw f).2≠0) at h'
      rwa [h] at h'
    rwa [pr_pc (x:=(raw e).2) ha ha' (ri e).isLt hl,pr_pc (x:=(raw f).2) ha ha' (ri f).isLt hr] at H

/-- Directed row steps enter the incidence graph by their actual matching
column, and the colour bridge connects the only short component. -/
theorem connected {m a : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a+2≤m) : ∀ v : Vert m a, Walk he (by omega : a<m) v none := by
  classical
  have ham : a<m := by omega
  let R : Nat → Vert m a := fun x => rn ⟨x%(2*m),Nat.mod_lt _ (by omega)⟩
  have rEq (x : Fin (2*m)) : R x.val=rn x := by
    exact congrArg rn (Fin.ext (Nat.mod_eq_of_lt x.isLt))
  have toRow (e : Tri m a) : Walk he ham (tn e) (R (ri e).val) := by
    rw [rEq]
    exact row_link he ham e
  have steps {x y : Nat} (H : Next m a x y) : Walk he ham (R x) (R y) := by
    obtain ⟨hx,hxa,hpc,hxy⟩ := H
    have hy : y<2*m := by
      rw [←hxy]
      have hb := pc_lt ham hx
      unfold sigmaInv
      split_ifs <;> omega
    have hs : sigma m a y=pc m a x := by
      rw [←hxy,sigma_sigmaInv hm he]
    have hy₀ : y≠0 := by
      intro hh
      rw [hh,sigma_fixed_zero ha] at hs
      exact hpc hs.symm
    let e : Tri m a := ofRaw (true,x) ⟨hx,hxa⟩
    let f : Tri m a := ofRaw (false,y) ⟨hy,hy₀⟩
    have c : ci he ham e=ci he ham f := by
      apply Fin.ext
      simp only [ci_value,e,f,raw_ofRaw]
      exact hs.symm
    have p := col_link he ham e
    rw [c] at p
    exact .join (OddPathConnectivity.reach_symm (toRow e))
      (.join p (.join (OddPathConnectivity.reach_symm (col_link he ham f)) (toRow f)))
  have liftSteps {x y : Nat} (H : Relation.ReflTransGen (Next m a) x y) :
      Walk he ham (R x) (R y) := by
    induction H with
    | refl => exact .refl _
    | tail _ step ih => exact .join ih (steps step)
  have main (x : Nat) (hx : x<2*m) (hxa : x≠a) (hxa₁ : x≠a+1) :
      Walk he ham (R 0) (R x) :=
    liftSteps (main_path hm he ha ham hx hxa hxa₁)
  let x := a+1
  let y := a+1+m
  let u : Tri m a := ofRaw (true,x) ⟨by dsimp [x]; omega,by dsimp [x]; omega⟩
  let v : Tri m a := ofRaw (true,y) ⟨by dsimp [y]; omega,by dsimp [y]; omega⟩
  have uv₀ : colour m a (raw u)=2*x+1 := by
    have hu : x<2*m := by dsimp [x]; omega
    have hu' := (oddSource_label hm ha ham hu).2
    have hu₀ : x+1≠a := by dsimp [x]; omega
    have hu₁ : x≠a := by dsimp [x]; omega
    change colour m a (true,x)=2*x+1
    simpa only [oddSource,if_neg hu₀,if_neg hu₁,
      Nat.mod_eq_of_lt (by dsimp [x]; omega : 2*x+1<2*m)] using hu'
  have uv₁ : colour m a (raw v)=2*x+1 := by
    have hv : y<2*m := by dsimp [y]; omega
    have hv' := (oddSource_label hm ha ham hv).2
    have hv₀ : y+1≠a := by dsimp [y]; omega
    have hv₁ : y≠a := by dsimp [y]; omega
    change colour m a (true,y)=2*x+1
    rw [show (2*y+1)=(2*x+1)+2*m by dsimp [x,y]; omega,
      Nat.add_mod (2*x+1) (2*m) (2*m),Nat.mod_self,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (by dsimp [x]; omega : 2*x+1<2*m)] at hv'
    simpa only [oddSource,if_neg hv₀,if_neg hv₁] using hv'
  have uu : (zi u).val≠0 ∧ (zi u).val≠2*a := by
    change colour m a (raw u)≠0 ∧ colour m a (raw u)≠2*a
    rw [uv₀]
    dsimp [x]
    omega
  have vv : (zi v).val≠0 ∧ (zi v).val≠2*a := by
    change colour m a (raw v)≠0 ∧ colour m a (raw v)≠2*a
    rw [uv₁]
    dsimp [x]
    omega
  have kuv : (⟨zi u,uu⟩ : DoubleZ m a)=⟨zi v,vv⟩ :=
    Subtype.ext (Fin.ext (uv₀.trans uv₁.symm))
  have uv : Walk he ham (R x) (R y) := by
    have h := colour_link he ham u uu
    rw [kuv] at h
    exact .join (OddPathConnectivity.reach_symm (toRow u))
      (.join h (.join (OddPathConnectivity.reach_symm (colour_link he ham v vv)) (toRow v)))
  have allRow (i : Fin (2*m)) : Walk he ham (rn i) (R 0) := by
    rw [←rEq i]
    by_cases H₁ : i.val=a+1
    · rw [H₁]
      exact .join uv (OddPathConnectivity.reach_symm
        (main y (by dsimp [y]; omega) (by dsimp [y]; omega) (by dsimp [y]; omega)))
    by_cases H₂ : i.val=a
    · rw [H₂]
      exact .join (OddPathConnectivity.reach_symm (steps (short_edge hm ha ham)))
        (.join uv (OddPathConnectivity.reach_symm
          (main y (by dsimp [y]; omega) (by dsimp [y]; omega) (by dsimp [y]; omega))))
    · exact OddPathConnectivity.reach_symm (main i.val i.isLt H₂ H₁)
  have allTri (e : Tri m a) : Walk he ham (tn e) (R 0) :=
    .join (row_link he ham e) (allRow (ri e))
  let f := ofRaw (evenSource m a m)
    (evenSource_label hm he ha ham (by omega : m<2*m) (by omega) (by omega)).1
  have free : Walk he ham (R 0) none := by
    have h : (zi f).val=0 := by
      change colour m a (raw f)=0
      dsimp only [f]
      rw [raw_ofRaw,(evenSource_label hm he ha ham (by omega : m<2*m) (by omega) (by omega)).2,
        Nat.mod_self]
    exact .join (OddPathConnectivity.reach_symm (allTri f)) (free_link he ham f (.inl h))
  intro w
  rcases w with _ | (e | (r | (c | z)))
  · exact .refl _
  · exact .join (allTri e) free
  · exact .join (allRow r) free
  · by_cases h : c.val=0
    · obtain ⟨e,_,hcol⟩ := col_source hm he ha ham c true (by change c.val≠a; omega)
      rw [←hcol]
      exact .join (OddPathConnectivity.reach_symm (col_link he ham e))
        (.join (allTri e) free)
    · obtain ⟨e,_,hcol⟩ := col_source hm he ha ham c false (by simp [h])
      rw [←hcol]
      exact .join (OddPathConnectivity.reach_symm (col_link he ham e))
        (.join (allTri e) free)
  · have hz := z.val.isLt
    let k := z.val.val/2
    have hk : k<m := by dsimp [k]; omega
    by_cases hp : z.val.val%2=0
    · have ek : 2*k=z.val.val := by dsimp [k]; omega
      have h₀ : k≠0 := by intro h; rw [h,Nat.mul_zero] at ek; exact z.property.1 ek.symm
      let e := ofRaw (evenSource m a k)
        (evenSource_label hm he ha ham (by omega : k<2*m) h₀ (by omega)).1
      have ez : zi e=z.val := by
        apply Fin.ext
        change colour m a (raw e)=z.val.val
        dsimp only [e]
        rw [raw_ofRaw,(evenSource_label hm he ha ham (by omega : k<2*m) h₀ (by omega)).2,
          Nat.mod_eq_of_lt (by omega : 2*k<2*m),ek]
      have P : (zi e).val≠0 ∧ (zi e).val≠2*a := by rw [ez]; exact z.property
      have h := colour_link he ham e P
      rw [show (⟨zi e,P⟩ : DoubleZ m a)=z from Subtype.ext ez] at h
      exact .join (OddPathConnectivity.reach_symm h) (.join (allTri e) free)
    · have ek : 2*k+1=z.val.val := by dsimp [k]; omega
      let e := ofRaw (oddSource m a k) (oddSource_label hm ha ham (by omega : k<2*m)).1
      have ez : zi e=z.val := by
        apply Fin.ext
        change colour m a (raw e)=z.val.val
        dsimp only [e]
        rw [raw_ofRaw,(oddSource_label hm ha ham (by omega : k<2*m)).2,
          Nat.mod_eq_of_lt (by omega : 2*k+1<2*m),ek]
      have P : (zi e).val≠0 ∧ (zi e).val≠2*a := by rw [ez]; exact z.property
      have h := colour_link he ham e P
      rw [show (⟨zi e,P⟩ : DoubleZ m a)=z from Subtype.ext ez] at h
      exact .join (OddPathConnectivity.reach_symm h) (.join (allTri e) free)

#print axioms row_source
#print axioms col_source
#print axioms row_key
#print axioms col_key
#print axioms connected

end DensePrime.EvenEqualWiring
