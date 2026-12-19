import DensePrimeProjectionColourProfiles
import DensePrimeWeightedWiring
import DensePrimeFinMissingOne
import DensePrimeOddPathResources
import DensePrimePathSlots

/-! Actual modulo-2h matching from a weighted, rainbow bottom path.
The weighted path is explicit input; existence of that path and choice
of its slope do not belong to this theorem. -/
namespace DensePrime.WeightedMatching

open BinaryCarry LiftRealization OddPathWiring OddPathResources TriangleIncidence
open scoped BigOperators

private def keeps (a d : Nat) (p q : Bool) (x : Nat) (b : Bool) : Prop :=
  (x≠a ∨ b≠p) ∧ (x≠d ∨ b≠q)

private theorem bool_avoid (b c : Bool) : b≠c ↔ b= !c := by cases b <;> cases c <;> decide

private theorem allowed_move {h c e : Nat} (v : Fin h → Nat) (hv : Function.Injective v)
    (hc : c<h) (he : e<h) (hne : c≠e) (b0 b1 w : Bool) (x : Fin h) :
    keeps (v ⟨c,hc⟩) (v ⟨e,he⟩) b0 b1 (v x) w ↔
      highAllowed c e b0 b1 x.val w := by
  have h₀ : v x = v ⟨c,hc⟩ ↔ x.val=c :=
    ⟨fun he => congrArg Fin.val (hv he),fun he => congrArg v (Fin.ext he)⟩
  have h₁ : v x = v ⟨e,he⟩ ↔ x.val=e :=
    ⟨fun he => congrArg Fin.val (hv he),fun he => congrArg v (Fin.ext he)⟩
  unfold keeps highAllowed
  simp only [ne_eq,h₀,h₁]
  by_cases hx₀ : x.val=c
  · have hx₁ : x.val≠e := fun hh => hne (hx₀.symm.trans hh)
    simpa [hx₀,hne] using bool_avoid w b0
  · by_cases hx₁ : x.val=e
    · simpa [hx₁,Ne.symm hne] using bool_avoid w b1
    · simp [hx₀,hx₁]

private theorem profile_move {ι : Type*} {h : Nat} (f : ι → Fin h)
    (v : Fin h → Nat) (hv : Function.Injective v) (bits : ι → Bool)
    (A B : Nat → Bool → Prop) (j : Fin h)
    (hc : ∀ b, B (v j) b ↔ A j.val b)
    (H : Profile (fun k => (f k).val) bits A j.val) :
    Profile (fun k => v (f k)) bits B (v j) := by
  have he (i : ι) : v (f i) = v j ↔ (f i).val=j.val :=
    ⟨fun hh => congrArg Fin.val (hv hh),fun hh => congrArg v (Fin.ext hh)⟩
  cases H with
  | empty no noOcc =>
    exact .empty (fun b hh => no b ((hc b).mp hh)) (fun i hh => noOcc i ((he i).mp hh))
  | single i h₀ h₁ h₂ =>
    exact .single i ((he i).mpr h₀) (fun x hh => h₁ x ((he x).mp hh))
      (fun b => (hc b).trans (h₂ b))
  | double i k h₀ h₁ ho hp hm =>
    exact .double i k ((he i).mpr h₀) ((he k).mpr h₁)
      (fun x hh => ho x ((he x).mp hh)) hp (fun b => (hc b).mpr (hm b))

private theorem used_iff {h a d z : Nat} {p q : Bool} (ha : a<h) (hd : d<h) :
    LiftInterface.used h (keeps a d p q) z ↔
      z<2*h ∧ z≠encode h a p ∧ z≠encode h d q := by
  constructor
  · rintro ⟨x,b,hx,⟨ht,hs⟩,rfl⟩
    refine ⟨encode_lt hx b,?_,?_⟩
    · intro he
      obtain ⟨h₁,h₂⟩ := encode_inj hx ha he
      exact ht.elim (fun hh => hh h₁) (fun hh => hh h₂)
    · intro he
      obtain ⟨h₁,h₂⟩ := encode_inj hx hd he
      exact hs.elim (fun hh => hh h₁) (fun hh => hh h₂)
  · rintro ⟨hz,hza,hzd⟩
    obtain ⟨x,b,hx,he⟩ := encode_surj hz
    refine ⟨x,b,hx,⟨?_,?_⟩,he⟩
    · by_cases hh : x=a
      · right
        intro hbit
        apply hza
        rw [← he,hh,hbit]
      · exact Or.inl hh
    · by_cases hh : x=d
      · right
        intro hbit
        apply hzd
        rw [← he,hh,hbit]
      · exact Or.inl hh

private theorem mul_left_bijective {h : Nat} (u : (ZMod h)ˣ) :
    Function.Bijective (fun x : ZMod h => (u : ZMod h)*x) := by
  have hu₁ : (↑u⁻¹ : ZMod h)*(u : ZMod h)=1 := by simp
  have hu₂ : (u : ZMod h)*(↑u⁻¹ : ZMod h)=1 := by simp
  constructor
  · intro x y he
    have q := congrArg (fun a : ZMod h => (↑u⁻¹ : ZMod h)*a) he
    simpa only [← mul_assoc,hu₁,one_mul] using q
  · intro x
    exact ⟨(↑u⁻¹ : ZMod h)*x,by change (u:ZMod h)*((↑u⁻¹ : ZMod h)*x)=x; rw [← mul_assoc,hu₂,one_mul]⟩

private theorem representatives {h : Nat} [NeZero h] {v : Fin h → ZMod h}
    (hv : Function.Bijective v) :
    Function.Injective (fun i => (v i).val) ∧
      ∀ x : Nat, x<h → ∃ i : Fin h, (v i).val=x := by
  constructor
  · intro i j he
    exact hv.1 (ZMod.val_injective _ he)
  · intro x hx
    obtain ⟨i,hi⟩ := hv.2 (x:ZMod h)
    exact ⟨i,(congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt hx)⟩

/-- A bottom path with a unit slope and unit diagonal factor, missing
one nonzero projected colour, gives a full two-hole rainbow for all four
actual high bits. This proves the lift, not existence of the path. -/
theorem rainbow_of_weighted_path {h : Nat} [NeZero h] (c : Fin h)
    (hc₀ : 0<c.val) (hc₁ : c.val<h-1)
    (v : Fin h ≃ ZMod h) (slope μ : (ZMod h)ˣ) (hμ : (μ:ZMod h)=1+(slope:ZMod h))
    (vc : v c=0) (tag : Step h → Fin h) (htagInj : Function.Injective tag)
    (miss : Fin h) (hmiss : ∀ i, tag i≠miss) (hmiss₀ : (miss.val:ZMod h)≠0)
    (htag : ∀ i, ((tag i).val : ZMod h) =
      v (initial i)+(slope:ZMod h)*v (terminal i)) (r0 ra c0 cb : Bool) :
    DensePrime.PathSlots.Rainbow h
      (encode h (v c).val r0) (encode h (v ⟨h-1,by omega⟩).val ra)
      (encode h ((slope:ZMod h)*v c).val c0) (encode h ((slope:ZMod h)*v ⟨0,by omega⟩).val cb) := by
  classical
  let first : Fin h := ⟨0,by have := c.isLt; omega⟩
  let last : Fin h := ⟨h-1,by have := c.isLt; omega⟩
  have hcl : c.val≠last.val := by change c.val≠h-1; omega
  have hcf : c.val≠first.val := by change c.val≠0; omega
  let w : Fin h → ZMod h := fun j => (slope:ZMod h)*v j
  let A : Fin h → Nat := fun j => (v j).val
  let B : Fin h → Nat := fun j => (w j).val
  let label : Triangle h c.val → ZMod h := ProjectionColourProfiles.labels v μ tag
  let z₀ : ZMod h := (μ:ZMod h)*v c
  let z₁ : ZMod h := miss.val
  have z₀zero : z₀=0 := by simp [z₀,vc]
  have hneq : z₁≠z₀ := by rw [z₀zero]; exact hmiss₀
  have diagonal_onto (z : ZMod h) (hz : z≠z₀) :
      ∃ j : Diag h c.val, label (.inl j)=z := by
    obtain ⟨a,ha⟩ := ((mul_left_bijective μ).2.comp v.surjective) z
    have hc' : a.val≠c.val := by
      intro he
      have he' : a=c := Fin.ext he
      apply hz
      simpa only [Function.comp_apply,he',z₀] using ha.symm
    exact ⟨⟨a,hc'⟩,ha⟩
  have arrow_onto (z : ZMod h) (hz : z≠z₁) :
      ∃ j : Step h, label (.inr j)=z := by
    let Y : Fin h := ⟨z.val,ZMod.val_lt _⟩
    have hn : Y≠miss := by
      intro he
      have hh : z.val=miss.val := congrArg Fin.val he
      apply hz
      change z=(miss.val:ZMod h)
      rw [← hh,ZMod.natCast_zmod_val]
    obtain ⟨i,hi⟩ := FinMissingOne.surj_off tag miss htagInj hmiss Y hn
    exact ⟨i,by change ((tag i).val:ZMod h)=z; rw [hi]; exact ZMod.natCast_zmod_val z⟩
  have hcover (z : WeightedWiring.Shared z₀ z₁) : ∃ e, label e=z.val := by
    obtain ⟨i,hi⟩ := diagonal_onto z.val z.property.1
    exact ⟨.inl i,hi⟩
  have hpair (e : Triangle h c.val) (hu : label e≠z₀) (hv : label e≠z₁) :
      ∃ f, e≠f ∧ label e=label f := by
    cases e with
    | inl j =>
      obtain ⟨i,hi⟩ := arrow_onto (label (.inl j)) hv
      exact ⟨.inr i,by simp,hi.symm⟩
    | inr j =>
      obtain ⟨i,hi⟩ := diagonal_onto (label (.inr j)) hu
      exact ⟨.inl i,by simp,hi.symm⟩
  have hfree : ∃ e, label e=z₀ ∨ label e=z₁ := by
    obtain ⟨i,hi⟩ := diagonal_onto z₁ hneq
    exact ⟨.inl i,.inr hi⟩
  let V : Nat → ZMod h := fun i => if hi : i<h then v ⟨i,hi⟩ else 0
  have V_lt (i : Nat) (hi : i<h) : V i=v ⟨i,hi⟩ := by simp [V,hi]
  have tag_w (i : Nat) (hi : i<h-1) :
      WeightedCutSums.arrow V (slope:ZMod h) i=((tag ⟨i,hi⟩).val:ZMod h) := by
    unfold WeightedCutSums.arrow
    rw [V_lt i (by omega),V_lt (i+1) (by omega)]
    exact (htag ⟨i,hi⟩).symm
  have diag_w (i : Nat) (hi : i<h) :
      WeightedCutSums.diagonal V (slope:ZMod h) i=(μ:ZMod h)*v ⟨i,hi⟩ := by
    simp only [WeightedCutSums.diagonal,V_lt i hi,←hμ]
  have hD {i j : Nat} (hi : i<h) (hj : j<h)
      (he : WeightedCutSums.diagonal V (slope:ZMod h) i=WeightedCutSums.diagonal V (slope:ZMod h) j) : i=j := by
    rw [diag_w i hi,diag_w j hj] at he
    exact congrArg Fin.val (v.injective ((mul_left_bijective μ).1 he))
  have hA {i j : Nat} (hi : i<h-1) (hj : j<h-1)
      (he : WeightedCutSums.arrow V (slope:ZMod h) i=WeightedCutSums.arrow V (slope:ZMod h) j) : i=j := by
    rw [tag_w i hi,tag_w j hj] at he
    have hh := congrArg ZMod.val he
    have ht : tag ⟨i,hi⟩ = tag ⟨j,hj⟩ := Fin.ext (by
      simpa only [ZMod.val_natCast_of_lt (tag ⟨i,hi⟩).isLt,
        ZMod.val_natCast_of_lt (tag ⟨j,hj⟩).isLt] using hh)
    exact congrArg Fin.val (htagInj ht)
  have label_eq (e : Triangle h c.val) : WeightedCutSums.label V (slope:ZMod h) e=label e := by
    cases e with
    | inl j => exact diag_w j.val.val j.val.isLt
    | inr j => exact tag_w j.val j.isLt
  have v_first : v first≠0 := by
    intro he
    have eq := congrArg Fin.val (v.injective (he.trans vc.symm))
    change 0=c.val at eq
    omega
  have v_last : v last≠0 := by
    intro he
    have eq := congrArg Fin.val (v.injective (he.trans vc.symm))
    change h-1=c.val at eq
    omega
  have hGapL : (slope:ZMod h)*(V c.val-V 0)≠0 := by
    rw [V_lt c.val c.isLt,V_lt 0 first.isLt,vc]
    intro he
    have h₀ : (slope:ZMod h)*0=0 := mul_zero _
    have he' := (mul_left_bijective slope).1 (he.trans h₀.symm)
    exact v_first (by simpa only [zero_sub,neg_eq_zero] using he')
  have hGapR : V c.val-V (h-1)≠0 := by
    rw [V_lt c.val c.isLt,V_lt (h-1) last.isLt,vc,zero_sub]
    intro hneg
    exact v_last (neg_eq_zero.mp hneg)
  have hSL : WeightedCutSums.LocalSingleton (@WeightedCutSums.firstSide h c.val) label := by
    obtain ⟨e,he,hE⟩ := WeightedCutSums.first_singleton c.isLt V (slope:ZMod h) (@hD) (@hA) hGapL
    exact ⟨e,he,fun f hf heq => hE f hf (by rwa [label_eq e,label_eq f])⟩
  have hSR : WeightedCutSums.LocalSingleton (fun e : Triangle h c.val => ¬ WeightedCutSums.firstSide e) label := by
    obtain ⟨e,he,hE⟩ := WeightedCutSums.second_singleton c.isLt V (slope:ZMod h) (@hD) (@hA) hGapR
    exact ⟨e,he,fun f hf heq => hE f hf (by rwa [label_eq e,label_eq f])⟩
  let need : WeightedWiring.Resource h z₀ z₁ → ZMod 2
    | .inl j => rowDemand h c.val r0 ra j.val
    | .inr (.inl j) => colDemand c.val c0 cb j.val
    | .inr (.inr _) => 1
  let r := ProjectionColourProfiles.rowBase v (c:=c.val)
  let co := ProjectionColourProfiles.colBase v slope (c:=c.val)
  have hr (e : Triangle h c.val) : r e<h := ZMod.val_lt _
  have hco (e : Triangle h c.val) : co e<h := ZMod.val_lt _
  let t : Triangle h c.val → ZMod 2 := fun e => bitVal (carry h (r e) (co e))
  obtain ⟨bits,ht,hres⟩ := solve_open (WeightedWiring.slot label z₀ z₁)
    (WeightedWiring.connected c.isLt label z₀ z₁ hcover hpair hfree hSL hSR) t need
  have hsR (j : Fin h) : (∑ e, if OddPathWiring.resource e=some (OddPathWiring.row (c:=c.val) j)
       then bitVal (bits e) else 0)=rowDemand h c.val r0 ra j.val := by
    have H := hres (.inl j)
    simpa only [WeightedWiring.row_slot label z₀ z₁,need] using H
  have hsC (j : Fin h) : (∑ e, if OddPathWiring.resource e=some (OddPathWiring.col (c:=c.val) j)
       then bitVal (bits e) else 0)=colDemand c.val c0 cb j.val := by
    have H := hres (.inr (.inl j))
    simpa only [WeightedWiring.col_slot label z₀ z₁,need] using H
  have hrow := row_profiles (c:=c.val) (h:=h) (by omega) r0 ra bits hsR
  have hcol := col_profiles (c:=c.val) (h:=h) (by omega) c0 cb bits hsC
  obtain ⟨haInj,haOnto⟩ := representatives v.bijective
  obtain ⟨hbInj,hbOnto⟩ := representatives ((mul_left_bijective slope).comp v.bijective)
  have pR (a : Nat) (ha : a<h) :
      Profile r (fun e => bits (e,0)) (keeps (A c) (A last) r0 ra) a := by
    obtain ⟨i,rfl⟩ := haOnto a ha
    exact profile_move ri A haInj _ _ _ i
      (fun b => allowed_move A haInj c.isLt last.isLt hcl r0 ra b i)
      (hrow i.val i.isLt)
  have pC (a : Nat) (ha : a<h) :
      Profile co (fun e => bits (e,1)) (keeps (B c) (B first) c0 cb) a := by
    obtain ⟨i,rfl⟩ := hbOnto a ha
    exact profile_move ci B hbInj _ _ _ i
      (fun b => allowed_move B hbInj c.isLt first.isLt hcf c0 cb b i)
      (hcol i.val i.isLt)
  let ofColour (z : ZMod h) : WeightedWiring.Resource h z₀ z₁ :=
    if H : z≠z₀ ∧ z≠z₁ then .inr (.inr ⟨z,H⟩) else .inl first
  have colourBits (i j : Triangle h c.val) (hne : i≠j)
      (hb : base h (r i) (co i) = base h (r j) (co j)) :
      bitVal (bits (i,2))+bitVal (bits (j,2))=1 := by
    refine ProjectionColourProfiles.colour_bits_of_projected_collision v slope μ hμ v.injective
      c.isLt tag htagInj miss hmiss htag (WeightedWiring.slot label z₀ z₁)
      ofColour bits ?_ ?_ hne hb
    · intro z hz₀ hz₁ e
      simpa only [ofColour,dif_pos (show z≠z₀ ∧ z≠z₁ from ⟨hz₀,hz₁⟩)] using
        WeightedWiring.colour_slot label z₀ z₁ e ⟨z,⟨hz₀,hz₁⟩⟩
    · intro z hz₀ hz₁
      simpa only [ofColour,dif_pos (show z≠z₀ ∧ z≠z₁ from ⟨hz₀,hz₁⟩),need] using
        hres (.inr (.inr ⟨z,⟨hz₀,hz₁⟩⟩))
  obtain ⟨rows,cols,hri,hci,hro,hcl,hcolors⟩ := lift_with_triangle_equations hr hco pR pC ht colourBits
  have hR a := (used_iff (z:=a) (ZMod.val_lt (v c)) (ZMod.val_lt (v last))).symm.trans (hro a)
  have hC a := (used_iff (z:=a) (ZMod.val_lt (w c)) (ZMod.val_lt (w first))).symm.trans (hcl a)
  exact DensePrime.PathSlots.rainbow_of_index rows cols hri hci hR hC hcolors

#print axioms rainbow_of_weighted_path

end DensePrime.WeightedMatching
