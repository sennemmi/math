import DensePrimeEvenEqualWiring
import DensePrimePathSlots

open scoped BigOperators

/-! Actual binary-carry matching for the even equal-gap branch.
The four prescribed high bits are independent. -/
namespace DensePrime.EvenEqualLift

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.TriangleIncidence
open DensePrime.EvenEqualRotation DensePrime.EvenEqualColours DensePrime.EvenEqualWiring

private def keeps (a : Nat) (h0 ha : Bool) (x : Nat) (b : Bool) : Prop :=
  (x≠0 ∨ b≠h0) ∧ (x≠a ∨ b≠ha)

private def want (a : Nat) (h0 ha : Bool) (x : Nat) : ZMod 2 :=
  if x=0 then bitVal (!h0) else if x=a then bitVal (!ha) else 1

private theorem bit_inj : Function.Injective bitVal := by
  exact (by decide : ∀ a b : Bool, bitVal a=bitVal b → a=b)

private theorem avoids (a b : Bool) : a≠b ↔ a=(!b) := by
  cases a <;> cases b <;> decide

private theorem used_iff {h a z : Nat} {h0 ha : Bool} (hh : 0<h) (ha' : a<h) :
    LiftInterface.used h (keeps a h0 ha) z ↔
    z<2*h ∧ z≠encode h 0 h0 ∧ z≠encode h a ha := by
  constructor
  · rintro ⟨x,b,hx,⟨p,q⟩,rfl⟩
    refine ⟨encode_lt hx b,?_,?_⟩
    · intro e
      obtain ⟨e₁,e₂⟩ := encode_inj hx hh e
      exact p.elim (fun h => h e₁) (fun h => h e₂)
    · intro e
      obtain ⟨e₁,e₂⟩ := encode_inj hx ha' e
      exact q.elim (fun h => h e₁) (fun h => h e₂)
  · rintro ⟨hz,hz₀,hza⟩
    obtain ⟨x,b,hx,he⟩ := encode_surj hz
    refine ⟨x,b,hx,⟨?_,?_⟩,he⟩
    · by_cases h : x=0
      · exact Or.inr (fun e => hz₀ (by rw [←he,h,e]))
      · exact Or.inl h
    · by_cases h : x=a
      · exact Or.inr (fun e => hza (by rw [←he,h,e]))
      · exact Or.inl h

private theorem sum_one {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (i : ι) (H : ∀ k, P k ↔ k=i) (f : ι → ZMod 2) :
    (∑ k, if P k then f k else 0)=f i := by
  classical
  simp_rw [H]
  simp

private theorem sum_two {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (i j : ι) (hij : i≠j) (H : ∀ k, P k ↔ k=i ∨ k=j) (f : ι → ZMod 2) :
    (∑ k, if P k then f k else 0)=f i+f j := by
  classical
  let g : ι → ZMod 2 := fun k => if P k then f k else 0
  have sub : ({i,j} : Finset ι) ⊆ Finset.univ := fun x _ => Finset.mem_univ x
  have off (x : ι) (_ : x∈(Finset.univ : Finset ι)) (hx : x∉({i,j} : Finset ι)) : g x=0 := by
    have hp : ¬P x := by simpa only [H x,Finset.mem_insert,Finset.mem_singleton] using hx
    simp [g,hp]
  change (∑ k, g k)=_
  rw [← Finset.sum_subset sub off,Finset.sum_pair hij]
  have pi : P i := (H i).mpr (Or.inl rfl)
  have pj : P j := (H j).mpr (Or.inr rfl)
  simp [g,pi,pj]

private theorem profile_side {m a : Nat} [Fintype (Tri m a)]
    (ha : 0<a) (f : Tri m a → Fin (2*m)) (b : Tri m a → Bool) (h0 h1 : Bool)
    (has : ∀ i k, (if k then i.val≠a else i.val≠0) ↔
      ∃ e : Tri m a, (raw e).1=k ∧ f e=i)
    (key : ∀ {e t}, (raw e).1=(raw t).1 → f e=f t → e=t)
    (eqs : ∀ i : Fin (2*m), (∑ e, if f e=i then bitVal (b e) else 0)=want a h0 h1 i.val) :
    ∀ x, x<2*m → Profile (fun e => (f e).val) b (keeps a h0 h1) x := by
  classical
  intro x hx
  let i : Fin (2*m) := ⟨x,hx⟩
  have hfi (e : Tri m a) : f e=i ↔ (f e).val=x :=
    ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  have F := eqs i
  by_cases eq0 : x=0
  · obtain ⟨j,hj,hji⟩ := (has i true).mp (by dsimp [i]; omega)
    have only (e : Tri m a) : f e=i ↔ e=j := by
      refine ⟨fun hf => ?_, fun h => h.symm ▸ hji⟩
      have hh : (raw e).1=true := by
        cases h : (raw e).1
        · have z := (has i false).mpr ⟨e,h,hf⟩
          change x≠0 at z
          exact (z eq0).elim
        · rfl
      exact key (hh.trans hj.symm) (hf.trans hji.symm)
    rw [sum_one (fun e => f e=i) j only] at F
    have bj : b j=(!h0) := bit_inj (by simpa [want,i,eq0] using F)
    exact .single j ((hfi j).mp hji) (fun e h => (only e).mp ((hfi e).mpr h))
      (fun b' => by simp [keeps,eq0,(Nat.ne_of_gt ha).symm,avoids,bj])
  · by_cases eqa : x=a
    · obtain ⟨j,hj,hji⟩ := (has i false).mp (by exact eq0)
      have only (e : Tri m a) : f e=i ↔ e=j := by
        refine ⟨fun hf => ?_, fun h => h.symm ▸ hji⟩
        have hh : (raw e).1=false := by
          cases h : (raw e).1
          · rfl
          · have z := (has i true).mpr ⟨e,h,hf⟩
            change x≠a at z
            exact (z eqa).elim
        exact key (hh.trans hj.symm) (hf.trans hji.symm)
      rw [sum_one (fun e => f e=i) j only] at F
      have bj : b j=(!h1) := bit_inj (by simpa [want,i,eq0,eqa,Nat.ne_of_gt ha] using F)
      exact .single j ((hfi j).mp hji) (fun e h => (only e).mp ((hfi e).mpr h))
        (fun b' => by simp [keeps,eq0,eqa,Nat.ne_of_gt ha,avoids,bj])
    · obtain ⟨j,hj,hji⟩ := (has i false).mp (by exact eq0)
      obtain ⟨k,hk,hki⟩ := (has i true).mp (by exact eqa)
      have djk : j≠k := by
        intro e
        have H := congrArg (fun t : Tri m a => (raw t).1) e
        rw [hj,hk] at H
        cases H
      have only (e : Tri m a) : f e=i ↔ e=j ∨ e=k := by
        constructor
        · intro h
          cases eq : (raw e).1
          · exact Or.inl (key (eq.trans hj.symm) (h.trans hji.symm))
          · exact Or.inr (key (eq.trans hk.symm) (h.trans hki.symm))
        · rintro (rfl | rfl)
          · exact hji
          · exact hki
      rw [sum_two (fun e => f e=i) j k djk only] at F
      exact .double j k ((hfi j).mp hji) ((hfi k).mp hki)
        (fun e h => (only e).mp ((hfi e).mpr h))
        (by simpa [want,i,eq0,eqa] using F)
        (fun b' => by simp [keeps,eq0,eqa])

private theorem fin3_cases (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  exact (by decide : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2) j

private theorem sum_resource {m a : Nat} [Fintype (Tri m a)] (he : m%2=0) (ha : a<m)
    (b : Tri m a × Fin 3 → Bool) (s : Res m a) (j : Fin 3)
    (P : Tri m a → Prop) [DecidablePred P]
    (H : ∀ e i, resource he ha (e,i)=some s ↔ i=j ∧ P e) :
    (∑ t, if resource he ha t=some s then bitVal (b t) else 0)=
    ∑ e, if P e then bitVal (b (e,j)) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [H e]
  by_cases h : P e
  · simpa [h]
  · simp [h]

private theorem row_resource {m a : Nat} (he : m%2=0) (ha : a<m)
    (e : Tri m a) (i : Fin 3) (r : Fin (2*m)) :
    resource he ha (e,i)=some (.inl r) ↔ i=0 ∧ ri e=r := by
  rcases fin3_cases i with rfl|rfl|rfl
  · simp [resource]
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · unfold resource
    simp only [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
    split <;> simp

private theorem col_resource {m a : Nat} (he : m%2=0) (ha : a<m)
    (e : Tri m a) (i : Fin 3) (c : Fin (2*m)) :
    resource he ha (e,i)=some (.inr (.inl c)) ↔ i=1 ∧ ci he ha e=c := by
  rcases fin3_cases i with rfl|rfl|rfl
  · simp [resource]
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · unfold resource
    simp only [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
    split <;> simp

private theorem colour_resource {m a : Nat} (he : m%2=0) (ha : a<m)
    (e : Tri m a) (i : Fin 3) (z : DoubleZ m a) :
    resource he ha (e,i)=some (.inr (.inr z)) ↔ i=2 ∧ zi e=z.val := by
  rcases fin3_cases i with rfl|rfl|rfl
  · simp [resource]
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · by_cases h : zi e=z.val
    · have hz : (zi e).val≠0 ∧ (zi e).val≠2*a := by rw [h]; exact z.property
      have heq : (⟨zi e,hz⟩ : DoubleZ m a)=z := Subtype.ext h
      simp [resource,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,hz,heq,h,z.property.1,z.property.2]
    · simp only [resource,Prod.snd,show (2:Fin 3)≠0 by decide,
        show (2:Fin 3)≠1 by decide,if_false,h,and_false,iff_false]
      split
      · intro eq
        apply h
        exact congrArg (fun t : DoubleZ m a => t.val)
          (by simpa only [Option.some.injEq,Sum.inr.injEq] using eq)
      · simp

private theorem two_in_fibre {m a : Nat} (hm : 4≤m) (he : m%2=0) (ha : 0<a) (ham : a<m)
    {e f : Tri m a} (hne : e≠f) (H : zi e=zi f) :
    ∃ z : DoubleZ m a, ∀ g : Tri m a, zi g=z.val ↔ g=e ∨ g=f := by
  let z := (zi e).val
  let k := z/2
  have hz : z<2*m := (zi e).isLt
  have hk : k<m := by dsimp [k]; omega
  have rule (p q : Bool×Nat) (eq : ∀ g : Tri m a,
      zi g=zi e ↔ raw g=p ∨ raw g=q) :
      ∀ g : Tri m a, zi g=zi e ↔ g=e ∨ g=f := by
    intro g
    constructor
    · intro Hg
      have gcode := (eq g).mp Hg
      have ecode := (eq e).mp rfl
      have fcode := (eq f).mp H.symm
      rcases gcode with G|G <;> rcases ecode with E|E <;> rcases fcode with F|F
      · exact Or.inl (raw_inj (G.trans E.symm))
      · exact Or.inl (raw_inj (G.trans E.symm))
      · exact Or.inr (raw_inj (G.trans F.symm))
      · exact (hne (raw_inj (E.trans F.symm))).elim
      · exact (hne (raw_inj (E.trans F.symm))).elim
      · exact Or.inr (raw_inj (G.trans F.symm))
      · exact Or.inl (raw_inj (G.trans E.symm))
      · exact Or.inl (raw_inj (G.trans E.symm))
    · rintro (rfl|rfl)
      · rfl
      · exact H.symm
  by_cases eo : z%2=0
  · have ez : 2*k=z := by dsimp [k]; omega
    have code (g : Tri m a) : zi g=zi e ↔
        (k≠0 ∧ raw g=evenSource m a k) ∨ (k≠a ∧ raw g=evenSource m a (k+m)) := by
      change zi g=zi e ↔ _
      rw [show zi g=zi e ↔ (zi g).val=(zi e).val from ⟨congrArg Fin.val,Fin.ext⟩]
      change colour m a (raw g)=z ↔ _
      rw [←ez]
      exact even_fibre hm he ha ham hk g.property
    have h₀ : k≠0 := by
      intro eq
      have ge := ((code e).mp rfl).resolve_left (fun h => h.1 eq)
      have gf := ((code f).mp H.symm).resolve_left (fun h => h.1 eq)
      exact hne (raw_inj (ge.2.trans gf.2.symm))
    have h₁ : k≠a := by
      intro eq
      have ge := ((code e).mp rfl).resolve_right (fun h => h.1 eq)
      have gf := ((code f).mp H.symm).resolve_right (fun h => h.1 eq)
      exact hne (raw_inj (ge.2.trans gf.2.symm))
    have zo : z≠0 := by omega
    have za : z≠2*a := by omega
    exact ⟨⟨zi e,zo,za⟩,rule _ _ (fun g => by simpa [h₀,h₁] using code g)⟩
  · have ez : 2*k+1=z := by dsimp [k]; omega
    have zo : z≠0 := by omega
    have za : z≠2*a := by omega
    refine ⟨⟨zi e,zo,za⟩,rule (oddSource m a k) (oddSource m a (k+m)) ?_⟩
    intro g
    rw [show zi g=zi e ↔ (zi g).val=(zi e).val from ⟨congrArg Fin.val,Fin.ext⟩]
    change colour m a (raw g)=z ↔ _
    rw [←ez]
    exact odd_fibre hm he ha ham hk g.property

private theorem col_has {m a : Nat} (hm : 4≤m) (he : m%2=0) (ha : 0<a) (ham : a<m)
    (j : Fin (2*m)) (k : Bool) :
    (if k then j.val≠a else j.val≠0) ↔
      ∃ e : Tri m a, (raw e).1=k ∧ ci he ham e=j := by
  constructor
  · exact col_source hm he ha ham j k
  · rintro ⟨e,ek,ej⟩
    have h := congrArg Fin.val ej
    rw [ci_value,ek] at h
    cases k
    · change j.val≠0
      intro eq
      change sigma m a (raw e).2=j.val at h
      have E := congrArg (sigmaInv m a) (h.trans (eq.trans (sigma_fixed_zero (m:=m) ha).symm))
      rw [sigmaInv_sigma hm he,sigmaInv_sigma hm he] at E
      have H := e.property.2
      change (if (raw e).1 then (raw e).2≠a else (raw e).2≠0) at H
      simp only [ek, Bool.false_eq_true, if_false] at H
      exact H E
    · change j.val≠a
      change pc m a (raw e).2=j.val at h
      exact fun eq => pc_avoids ha ham (ri e).isLt (h.trans eq)

/-- Full matching with common noncentral projected gap a. All four actual
hole bits are arbitrary; no unresolved graph or colour premise remains. -/
theorem even_equal_rotation_rainbow {m a : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a+2≤m) (r0 ra c0 ca : Bool) :
    DensePrime.PathSlots.Rainbow (2*m)
      (encode (2*m) 0 r0) (encode (2*m) a ra)
      (encode (2*m) 0 c0) (encode (2*m) a ca) := by
  classical
  have ham : a<m := by omega
  let D : Res m a → ZMod 2
    | .inl i => want a r0 ra i.val
    | .inr (.inl i) => want a c0 ca i.val
    | .inr (.inr _) => 1
  obtain ⟨bits,ht,hs⟩ := solve_open (resource he ham) (connected hm he ha ha')
    (fun e => bitVal (carry (2*m) (ri e).val (ci he ham e).val)) D
  have er (i : Fin (2*m)) :
      (∑ e, if ri (a:=a) e=i then bitVal (bits (e,0)) else 0)=want a r0 ra i.val := by
    rw [← sum_resource he ham bits (.inl i) 0 (fun e => ri e=i) (fun _ _ => row_resource he ham _ _ i)]
    exact hs (.inl i)
  have ec (i : Fin (2*m)) :
      (∑ e, if ci he ham e=i then bitVal (bits (e,1)) else 0)=want a c0 ca i.val := by
    rw [← sum_resource he ham bits (.inr (.inl i)) 1 (fun e => ci he ham e=i)
      (fun _ _ => col_resource he ham _ _ i)]
    exact hs (.inr (.inl i))
  have pR := profile_side ha ri (fun e => bits (e,0)) r0 ra row_source
    (fun hb hr => row_key hb hr) er
  have pC := profile_side ha (ci he ham) (fun e => bits (e,1)) c0 ca (col_has hm he ha ham)
    (fun hb hc => col_key hm he ha ham hb hc) ec
  have hc (e f : Tri m a) (hef : e≠f)
      (hb : base (2*m) (ri e).val (ci he ham e).val=base (2*m) (ri f).val (ci he ham f).val) :
      bitVal (bits (e,2)) + bitVal (bits (f,2))=1 := by
    have dep (g : Tri m a) : ((ri g).val+(ci he ham g).val)%(2*m)=
        base (2*m) (ri g).val (ci he ham g).val := by
      have h₁ := (ri g).isLt
      have h₂ := (ci he ham g).isLt
      let s := (ri g).val+(ci he ham g).val
      change s%(2*m)=(if 2*m≤s then s-2*m else s)
      by_cases hl : 2*m≤s
      · rw [if_pos hl]
        have E : s=(s-2*m)+2*m := by omega
        conv => lhs; rw [E]
        rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
      · rw [if_neg hl,Nat.mod_eq_of_lt (by omega)]
    have hz : zi e=zi f := by
      apply Fin.ext
      rw [zi_value he ham,zi_value he ham,dep,dep]
      exact hb
    obtain ⟨z,hz⟩ := two_in_fibre hm he ha ham hef hz
    have hz' := hs (.inr (.inr z))
    change (∑ i, if resource he ham i=some (.inr (.inr z)) then bitVal (bits i) else 0)=1 at hz'
    rwa [sum_resource he ham bits (.inr (.inr z)) 2 (fun e => zi e=z.val)
      (fun _ _ => colour_resource he ham _ _ z),sum_two (fun e => zi e=z.val) e f hef hz] at hz'
  obtain ⟨r,c,hr,hc',hR,hC,H⟩ := lift_with_triangle_equations
    (fun e : Tri m a => (ri e).isLt) (fun e : Tri m a => (ci he ham e).isLt)
    pR pC ht hc
  exact DensePrime.PathSlots.rainbow_of_index r c hr hc'
    (fun _ => (used_iff (by omega) (by omega)).symm.trans (hR _))
    (fun _ => (used_iff (by omega) (by omega)).symm.trans (hC _)) H

#print axioms even_equal_rotation_rainbow

end DensePrime.EvenEqualLift
