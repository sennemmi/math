import DensePrimeOddPathColours
import DensePrimeOddPathResources
import DensePrimeOddPathConnectivity
import DensePrimePathSlots

/-! The actual two-hole matching from the odd unit-step bottom path,
connected incidence equations, and the exact row/column capacities.
Nonunit CRT steps and the exceptional equal projected distances are separate. -/
namespace DensePrime.OddUnitLift

open DensePrime.BinaryCarry DensePrime.LiftRealization
open DensePrime.OddUnitPath DensePrime.OddPathWiring DensePrime.OddPathColours
open DensePrime.OddPathResources DensePrime.TriangleIncidence
open DensePrime.OddPathConnectivity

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

private def need {h c : Nat} (r0 ra c0 cb : Bool) : Resource h c → ZMod 2
  | .inl j => rowDemand h c r0 ra j.val
  | .inr (.inl j) => colDemand c c0 cb j.val
  | .inr (.inr _) => 1

/-- Real lifted matching from the normalized cut position on the odd
unit-step path. The freely usable high bits of all four holes are inputs. -/
theorem rainbow_at_odd_unit_path {h : Nat} [NeZero h] (hh : h%2=1)
    (c : Fin h) (hc₀ : 0<c.val) (hc₁ : c.val<h-1) (hc : c.val≠miss h)
    (d : ZMod h) (u : (ZMod h)ˣ) (r0 ra c0 cb : Bool) :
    DensePrime.PathSlots.Rainbow h
      (encode h (V d u c.val).val r0) (encode h (V d u (h-1)).val ra)
      (encode h (V d u c.val).val c0) (encode h (V d u 0).val cb) := by
  classical
  let v : Fin h → Nat := fun i => (V d u i.val).val
  have hv (i : Fin h) : v i<h := ZMod.val_lt _
  have hi : Function.Injective v := by
    intro i j he
    apply (vertices_bijective d u).1
    have he₁ := congrArg (fun n : Nat => (n:ZMod h)) he
    simpa only [v,ZMod.natCast_zmod_val] using he₁
  have honto (x : Nat) (hx : x<h) : ∃ i : Fin h, v i=x := by
    obtain ⟨i,hi⟩ := (vertices_bijective d u).2 (x:ZMod h)
    exact ⟨i,(congrArg ZMod.val hi).trans (ZMod.val_natCast_of_lt hx)⟩
  have hpos : 0<h := by omega
  let last : Fin h := ⟨h-1,by omega⟩
  let first : Fin h := ⟨0,hpos⟩
  have hcl : c.val≠last.val := by change c.val≠h-1; omega
  have hcf : c.val≠first.val := by change c.val≠0; omega
  have hr (e : Triangle h c.val) : rowBase d u e<h := ZMod.val_lt _
  have hl (e : Triangle h c.val) : colBase d u e<h := ZMod.val_lt _
  let t : Triangle h c.val → ZMod 2 := fun e => bitVal (carry h (rowBase d u e) (colBase d u e))
  obtain ⟨bits,ht,hres⟩ :=
    solve_open resource (connected_to_free hh hc₀ hc₁ hc) t (need r0 ra c0 cb)
  have hrow := row_profiles (c:=c.val) (h:=h) (by omega) r0 ra bits
    (fun j => hres (row j))
  have hcol := col_profiles (c:=c.val) (h:=h) (by omega) c0 cb bits
    (fun j => hres (col j))
  have pR (a : Nat) (ha : a<h) :
      Profile (rowBase d u) (fun e => bits (e,0)) (keeps (v c) (v last) r0 ra) a := by
    obtain ⟨i,rfl⟩ := honto a ha
    exact profile_move ri v hi _ _ _ i
      (fun b => allowed_move v hi c.isLt last.isLt hcl r0 ra b i)
      (hrow i.val i.isLt)
  have pC (a : Nat) (ha : a<h) :
      Profile (colBase d u) (fun e => bits (e,1)) (keeps (v c) (v first) c0 cb) a := by
    obtain ⟨i,rfl⟩ := honto a ha
    exact profile_move ci v hi _ _ _ i
      (fun b => allowed_move v hi c.isLt first.isLt hcf c0 cb b i)
      (hcol i.val i.isLt)
  have hcolour (i j : Triangle h c.val) (hne : i≠j)
      (hbase : base h (rowBase d u i) (colBase d u i) =
        base h (rowBase d u j) (colBase d u j)) :
      bitVal (bits (i,2))+bitVal (bits (j,2))=1 :=
    colour_bits_of_projected_collision hh d u bits (fun j => hres (colour j)) hne hbase
  obtain ⟨r,col,hir,hic,hro,hco,hcolors⟩ :=
    lift_with_triangle_equations hr hl pR pC ht hcolour
  have hR a := (used_iff (z:=a) (hv c) (hv last)).symm.trans (hro a)
  have hC a := (used_iff (z:=a) (hv c) (hv first)).symm.trans (hco a)
  exact DensePrime.PathSlots.rainbow_of_index r col hir hic hR hC hcolors

/-- Odd cyclic base, two non-antipodal projected holes per side,
unit step d−a, and nonzero deleted projected colour a+d.
Actual matchings in the full modulo-2h table for all high bits. -/
theorem odd_unit_two_hole {h : Nat} [NeZero h] (hh : h%2=1)
    (a d : ZMod h) (u : (ZMod h)ˣ) (hu : (u:ZMod h)=d-a)
    (ha : a≠0) (hd : d≠0) (had : a+d≠0) (r0 ra c0 cb : Bool) :
    DensePrime.PathSlots.Rainbow h (encode h 0 r0) (encode h a.val ra)
      (encode h 0 c0) (encode h d.val cb) := by
  obtain ⟨c,hz⟩ := (vertices_bijective d u).2 0
  change V d u c.val=0 at hz
  obtain ⟨hfirst,hlast,_⟩ := endpoints_and_deleted_colour a d u hu
  have hc₀ : 0<c.val := by
    by_contra! he
    have h₀ : c.val=0 := by omega
    rw [h₀,hfirst] at hz
    exact hd hz
  have hc₁ : c.val<h-1 := by
    by_contra! he
    have h₁ : c.val=h-1 := by have := c.isLt; omega
    rw [h₁,hlast] at hz
    exact ha hz
  have hc : c.val≠miss h := by
    intro he
    have hpow : 2*miss h+1=h := by dsimp [miss,half]; omega
    have hcast := congrArg (fun z : Nat => (z:ZMod h)) hpow
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,ZMod.natCast_self] at hcast
    rw [he] at hz
    unfold V at hz
    apply had
    linear_combination 2*hz - (u:ZMod h)*hcast + hu
  simpa only [hz,ZMod.val_zero,hfirst,hlast] using
    rainbow_at_odd_unit_path hh c hc₀ hc₁ hc d u r0 ra c0 cb

#print axioms rainbow_at_odd_unit_path
#print axioms odd_unit_two_hole

end DensePrime.OddUnitLift
