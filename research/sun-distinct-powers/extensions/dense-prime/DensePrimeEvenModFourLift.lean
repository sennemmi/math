import DensePrimeEvenModFourResources
import DensePrimePathSlots

open scoped BigOperators

namespace DensePrime.EvenModFourLift

open DensePrime.BinaryCarry DensePrime.LiftRealization DensePrime.TriangleIncidence
open DensePrime.EvenModFourColours DensePrime.EvenModFourResources

def keeps (d0 d1 : Nat) (h0 ha : Bool) (x : Nat) (b : Bool) : Prop :=
  (x≠d0 ∨ b≠h0) ∧ (x≠d1 ∨ b≠ha)

def want (d0 d1 : Nat) (h0 ha : Bool) (x : Nat) : ZMod 2 :=
  if x=d0 then if x=d1 then 0 else bitVal (!h0) else if x=d1 then bitVal (!ha) else 1

private theorem bit_inj : Function.Injective bitVal := by
  exact (by decide : ∀ a b : Bool, bitVal a=bitVal b → a=b)

private theorem avoids (a b : Bool) : a≠b ↔ a=(!b) := by
  cases a <;> cases b <;> decide

theorem used_iff {h d0 d1 z : Nat} {h0 ha : Bool} (h0L : d0<h) (h1L : d1<h) :
    LiftInterface.used h (keeps d0 d1 h0 ha) z ↔
    z<2*h ∧ z≠encode h d0 h0 ∧ z≠encode h d1 ha := by
  constructor
  · rintro ⟨x,b,hx,⟨p,q⟩,rfl⟩
    refine ⟨encode_lt hx b,?_,?_⟩
    · intro e
      obtain ⟨e₁,e₂⟩ := encode_inj hx h0L e
      exact p.elim (fun h => h e₁) (fun h => h e₂)
    · intro e
      obtain ⟨e₁,e₂⟩ := encode_inj hx h1L e
      exact q.elim (fun h => h e₁) (fun h => h e₂)
  · rintro ⟨hz,hz₀,hza⟩
    obtain ⟨x,b,hx,he⟩ := encode_surj hz
    refine ⟨x,b,hx,⟨?_,?_⟩,he⟩
    · by_cases h : x=d0
      · exact Or.inr (fun e => hz₀ (by rw [←he,h,e]))
      · exact Or.inl h
    · by_cases h : x=d1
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

/-- One fibre per available layer; coincident holes use opposite bits and
leave the empty fibre. -/
theorem profile_side {T : Type*} [Fintype T] {h d0 d1 : Nat}
    (layer : T → Bool) (f : T → Fin h) (b : T → Bool) (h0 h1 : Bool)
    (hop : d0=d1 → h0≠h1)
    (has : ∀ i k, (if k then i.val≠d1 else i.val≠d0) ↔
      ∃ e : T, layer e=k ∧ f e=i)
    (key : ∀ {e t}, layer e=layer t → f e=f t → e=t)
    (eqs : ∀ i : Fin h, (∑ e, if f e=i then bitVal (b e) else 0)=want d0 d1 h0 h1 i.val) :
    ∀ x, x<h → Profile (fun e => (f e).val) b (keeps d0 d1 h0 h1) x := by
  classical
  intro x hx
  let i : Fin h := ⟨x,hx⟩
  have hfi (e : T) : f e=i ↔ (f e).val=x :=
    ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩
  have F := eqs i
  by_cases both : x=d0 ∧ x=d1
  · have hneq := hop (both.1.symm.trans both.2)
    apply Profile.empty
    · intro k
      have hb := (by decide : ∀ a b c : Bool, a≠b → c=a ∨ c=b) h0 h1 k hneq
      intro H
      exact hb.elim (H.1.resolve_left (fun h => h both.1)) (H.2.resolve_left (fun h => h both.2))
    · intro e he
      have ef := (hfi e).mpr he
      cases hb : layer e
      · have hn := (has i false).mpr ⟨e,hb,ef⟩
        exact hn both.1
      · have hn := (has i true).mpr ⟨e,hb,ef⟩
        exact hn both.2
  by_cases eq0 : x=d0
  · have eqa : x≠d1 := fun h => both ⟨eq0,h⟩
    have hd01 : d0≠d1 := fun h => eqa (eq0.trans h)
    obtain ⟨j,hj,hji⟩ := (has i true).mp eqa
    have only (e : T) : f e=i ↔ e=j := by
      refine ⟨fun hf => ?_, fun h => h.symm ▸ hji⟩
      have hh : layer e=true := by
        cases h : layer e
        · have z := (has i false).mpr ⟨e,h,hf⟩
          change x≠d0 at z
          exact (z eq0).elim
        · rfl
      exact key (hh.trans hj.symm) (hf.trans hji.symm)
    rw [sum_one (fun e => f e=i) j only] at F
    have bj : b j=(!h0) := bit_inj (by simpa [want,i,eq0,eqa,hd01] using F)
    exact .single j ((hfi j).mp hji) (fun e h => (only e).mp ((hfi e).mpr h))
      (fun b' => by simp [keeps,eq0,eqa,hd01,avoids,bj])
  · by_cases eqa : x=d1
    · have hd10 : d1≠d0 := fun h => eq0 (eqa.trans h)
      obtain ⟨j,hj,hji⟩ := (has i false).mp (by exact eq0)
      have only (e : T) : f e=i ↔ e=j := by
        refine ⟨fun hf => ?_, fun h => h.symm ▸ hji⟩
        have hh : layer e=false := by
          cases h : layer e
          · rfl
          · have z := (has i true).mpr ⟨e,h,hf⟩
            change x≠d1 at z
            exact (z eqa).elim
        exact key (hh.trans hj.symm) (hf.trans hji.symm)
      rw [sum_one (fun e => f e=i) j only] at F
      have bj : b j=(!h1) := bit_inj (by simpa [want,i,eq0,eqa,hd10] using F)
      exact .single j ((hfi j).mp hji) (fun e h => (only e).mp ((hfi e).mpr h))
        (fun b' => by simp [keeps,eq0,eqa,hd10,avoids,bj])
    · obtain ⟨j,hj,hji⟩ := (has i false).mp (by exact eq0)
      obtain ⟨k,hk,hki⟩ := (has i true).mp (by exact eqa)
      have djk : j≠k := by
        intro e
        have H := congrArg (fun t : T => layer t) e
        rw [hj,hk] at H
        cases H
      have only (e : T) : f e=i ↔ e=j ∨ e=k := by
        constructor
        · intro h
          cases eq : layer e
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

private theorem sum_resource {a n r : Nat} [Fintype (Tri a n r)] (D : Data a n r)
    (b : Tri a n r × Fin 3 → Bool) (s : Res a n r) (j : Fin 3)
    (P : Tri a n r → Prop) [DecidablePred P]
    (H : ∀ e i, resource D (e,i)=some s ↔ i=j ∧ P e) :
    (∑ t, if resource D t=some s then bitVal (b t) else 0)=
    ∑ e, if P e then bitVal (b (e,j)) else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro e _
  simp_rw [H e]
  by_cases h : P e
  · simpa [h]
  · simp [h]

private theorem row_resource {a n r : Nat} (D : Data a n r)
    (e : Tri a n r) (i : Fin 3) (v : LiveRows a n r) :
    resource D (e,i)=some (.inl v) ↔ i=0 ∧ ri e=v.val := by
  rcases fin3_cases i with rfl|rfl|rfl
  · change some (Sum.inl (rkey e))=some (Sum.inl v) ↔ _
    simp only [Option.some.injEq,Sum.inl.injEq,true_and]
    exact ⟨congrArg Subtype.val,fun h => Subtype.ext h⟩
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · unfold resource
    simp only [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
    split <;> simp

private theorem col_resource {a n r : Nat} (D : Data a n r)
    (e : Tri a n r) (i : Fin 3) (c : Fin (H a n)) :
    resource D (e,i)=some (.inr (.inl c)) ↔ i=1 ∧ ci D e=c := by
  rcases fin3_cases i with rfl|rfl|rfl
  · simp [resource]
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · unfold resource
    simp only [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,if_false]
    split <;> simp

private theorem colour_resource {a n r : Nat} (D : Data a n r)
    (e : Tri a n r) (i : Fin 3) (z : DoubleColour a n r) :
    resource D (e,i)=some (.inr (.inr z)) ↔ i=2 ∧ zi D e=z.val := by
  rcases fin3_cases i with rfl|rfl|rfl
  · simp [resource]
  · simp [resource,show (1:Fin 3)≠0 by decide]
  · by_cases h : zi D e=z.val
    · have hz : (zi D e).val≠2*(r%(a+n)) ∧ (zi D e).val≠2*a := by rw [h]; exact z.property
      have heq : (⟨zi D e,hz⟩ : DoubleColour a n r)=z := Subtype.ext h
      simp [resource,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,-zi_value,hz,heq,h,z.property]
    · simp only [resource,Prod.snd,show (2:Fin 3)≠0 by decide,
        show (2:Fin 3)≠1 by decide,if_false,h,and_false,iff_false]
      split
      · intro eq
        apply h
        exact congrArg (fun t : DoubleColour a n r => t.val)
          (by simpa only [Option.some.injEq,Sum.inr.injEq] using eq)
      · simp

/-- The exact colour fibre cardinality is kept as a separately checked input. -/
def ColourPair {a n r : Nat} (D : Data a n r) : Prop :=
  ∀ e f : Tri a n r, e≠f → zi D e=zi D f →
    ∃ z : DoubleColour a n r, ∀ g, zi D g=z.val ↔ g=e ∨ g=f

theorem rainbow {a n r : Nat} (D : Data a n r) (hrsep : r≠2*a)
    (connected : ∀ v : Vert a n r, Walk D v none)
    (pairs : ColourPair D) (rr r0 cr ca : Bool) (opposite : r=0 → rr≠r0) :
    DensePrime.PathSlots.Rainbow (H a n)
      (encode (H a n) r rr) (encode (H a n) 0 r0)
      (encode (H a n) r cr) (encode (H a n) (2*a) ca) := by
  classical
  have hh : 0<H a n := by have := D.ha; change 0<2*(a+n); omega
  have hcL : 2*a<H a n := by have := D.hn; change 2*a<2*(a+n); omega
  let demands : Res a n r → ZMod 2
    | .inl i => want r 0 rr r0 i.val.val
    | .inr (.inl i) => want r (2*a) cr ca i.val
    | .inr (.inr _) => 1
  obtain ⟨bits,ht,hs⟩ := solve_open (resource D) connected
    (fun e => bitVal (carry (H a n) (ri e).val (ci D e).val)) demands
  have er (i : Fin (H a n)) :
      (∑ e : Tri a n r, if ri e=i then bitVal (bits (e,0)) else 0)=want r 0 rr r0 i.val := by
    by_cases hi : i.val≠0 ∨ i.val≠r
    · let v : LiveRows a n r := ⟨i,hi⟩
      rw [← sum_resource D bits (.inl v) 0 (fun e => ri e=i)
        (fun _ _ => row_resource D _ _ v)]
      exact hs (.inl v)
    · have h0 : i.val=0 := by by_contra h; exact hi (Or.inl h)
      have hr : i.val=r := by by_contra h; exact hi (Or.inr h)
      have ne (e : Tri a n r) : ri e≠i := by
        intro he
        have hv := e.property.2
        change (if (raw e).1 then (ri e).val≠0 else (ri e).val≠r) at hv
        rw [he] at hv
        cases hb : (raw e).1
        · rw [hb] at hv; exact hv hr
        · rw [hb] at hv; exact hv h0
      simp [want,h0,hr.symm.trans h0,ne]
  have ec (i : Fin (H a n)) :
      (∑ e : Tri a n r, if ci D e=i then bitVal (bits (e,1)) else 0)=want r (2*a) cr ca i.val := by
    rw [← sum_resource D bits (.inr (.inl i)) 1 (fun e => ci D e=i)
      (fun _ _ => col_resource D _ _ i)]
    exact hs (.inr (.inl i))
  have pR := profile_side (fun e : Tri a n r => (raw e).1) ri
    (fun e => bits (e,0)) rr r0 opposite row_has (fun hb hx => row_key hb hx) er
  have pC := profile_side (fun e : Tri a n r => (raw e).1) (ci D)
    (fun e => bits (e,1)) cr ca (fun h => (hrsep h).elim) (col_has D)
    (fun hb hx => col_key D hb hx) ec
  have dep (g : Tri a n r) : (zi D g).val =
      base (H a n) (ri g).val (ci D g).val := by
    have h₁ := (ri g).isLt
    have h₂ := (ci D g).isLt
    let s := (ri g).val+(ci D g).val
    change s%(H a n)=(if H a n≤s then s-H a n else s)
    by_cases hl : H a n≤s
    · rw [if_pos hl,Nat.mod_eq_sub_mod hl,Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg hl,Nat.mod_eq_of_lt (by omega)]
  have hc (e f : Tri a n r) (hef : e≠f)
      (hb : base (H a n) (ri e).val (ci D e).val=base (H a n) (ri f).val (ci D f).val) :
      bitVal (bits (e,2)) + bitVal (bits (f,2))=1 := by
    have hz : zi D e=zi D f := Fin.ext (by rwa [dep,dep])
    obtain ⟨z,hz⟩ := pairs e f hef hz
    have hz' := hs (.inr (.inr z))
    change (∑ i, if resource D i=some (.inr (.inr z)) then bitVal (bits i) else 0)=1 at hz'
    rwa [sum_resource D bits (.inr (.inr z)) 2 (fun e => zi D e=z.val)
      (fun _ _ => colour_resource D _ _ z),sum_two (fun e => zi D e=z.val) e f hef hz] at hz'
  obtain ⟨rows,cols,hr,hc',hR,hC,HL⟩ := lift_with_triangle_equations
    (fun e : Tri a n r => (ri e).isLt) (fun e : Tri a n r => (ci D e).isLt)
    pR pC ht hc
  exact DensePrime.PathSlots.rainbow_of_index rows cols hr hc'
    (fun _ => (used_iff D.hr hh).symm.trans (hR _))
    (fun _ => (used_iff D.hr hcL).symm.trans (hC _)) HL

#print axioms profile_side
#print axioms rainbow

end DensePrime.EvenModFourLift
