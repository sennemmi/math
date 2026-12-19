import DensePrimeTwoHolePrimeBranches
import Mathlib.Data.Fintype.Card

/-! Exact transport from a legitimate length-(p−3) interval and an
arbitrary equally large column finset to a two-deleted-unit board.
The supplied board theorem is the only matching premise. -/
namespace DensePrime.PrimeIntervalTwoHole

open DensePrime.TwoHoleTransport
open DensePrime.TwoHolePrimeBranches

abbrev Interval (p r : Nat) :=
  {x : (ZMod p)ˣ // r+1≤(↑x : ZMod p).val ∧ (↑x : ZMod p).val≤r+(p-3)}

abbrev Columns {p : Nat} (X : Finset (ZMod p)ˣ) := {x : (ZMod p)ˣ // x∈X}

def AllowedRatio {p : Nat} [Fact p.Prime] (a b : (ZMod p)ˣ) : Prop :=
  (↑(b/a) : ZMod p)=(-1 : ZMod p) ∨
    (↑(b/a) : ZMod p)=2 ∨ (↑(b/a) : ZMod p)=(2 : ZMod p)⁻¹

private theorem cast_ne_zero {p u : Nat} [Fact p.Prime] (hu₀ : 0<u) (hu : u<p) :
    (u : ZMod p)≠0 := by
  intro h
  have e := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hu,ZMod.val_zero] at e
  omega

private theorem unit_from_val {p u : Nat} [Fact p.Prime] (hu₀ : 0<u) (hu : u<p) :
    ∃ x : (ZMod p)ˣ, (↑x : ZMod p).val=u := by
  let x : (ZMod p)ˣ := Units.mk0 (u:ZMod p) (cast_ne_zero hu₀ hu)
  exact ⟨x,ZMod.val_natCast_of_lt hu⟩

private theorem unit_val_inj {p : Nat} [Fact p.Prime] :
    Function.Injective (fun x : (ZMod p)ˣ => (↑x : ZMod p).val) := by
  intro x y h
  apply Units.ext
  exact (ZMod.natCast_zmod_val (↑x : ZMod p)).symm.trans
    ((congrArg (fun i : Nat => (i:ZMod p)) h).trans (ZMod.natCast_zmod_val (↑y : ZMod p)))

private theorem cast_sub_one {p : Nat} (hp : 0<p) :
    ((p-1:Nat):ZMod p)=(-1 : ZMod p) := by
  rw [Nat.cast_sub (by omega : 1≤p),ZMod.natCast_self,Nat.cast_one,zero_sub]

private theorem cast_sub_two {p : Nat} (hp : 2≤p) :
    ((p-2:Nat):ZMod p)=(-2 : ZMod p) := by
  have h : ((p-2:Nat):ZMod p)+2=0 := by
    change ((p-2:Nat):ZMod p)+((2:Nat):ZMod p)=0
    rw [←Nat.cast_add,show p-2+2=p by omega,ZMod.natCast_self]
  linear_combination h

/-- The two omitted row units have the actual field ratio associated
to their interval position. -/
theorem interval_row_holes {p r : Nat} [Fact p.Prime]
    (hp : 7≤p) (hr : r+(p-3)≤p-1) :
    ∃ a b : (ZMod p)ˣ, a≠b ∧ AllowedRatio a b ∧
      ∀ x : (ZMod p)ˣ,
      (r+1≤(↑x : ZMod p).val ∧ (↑x : ZMod p).val≤r+(p-3)) ↔ x≠a ∧ x≠b := by
  have ha₀ : 0<firstHole p r := by unfold firstHole; split <;> omega
  have hb₀ : 0<secondHole p r := by unfold secondHole; split <;> omega
  have ha₁ : firstHole p r<p := by unfold firstHole; split <;> omega
  have hb₁ : secondHole p r<p := by unfold secondHole; split <;> omega
  obtain ⟨a,av⟩ := unit_from_val ha₀ ha₁
  obtain ⟨b,bv⟩ := unit_from_val hb₀ hb₁
  have hn : firstHole p r≠secondHole p r := by
    unfold firstHole secondHole
    split <;> split <;> omega
  have hne : a≠b := by
    intro h
    apply hn
    exact av.symm.trans ((congrArg (fun x : (ZMod p)ˣ => (↑x : ZMod p).val) h).trans bv)
  have ac : (↑a : ZMod p)=(firstHole p r:ZMod p) := by
    exact (ZMod.natCast_zmod_val (↑a : ZMod p)).symm.trans
      (congrArg (fun i : Nat => (i:ZMod p)) av)
  have bc : (↑b : ZMod p)=(secondHole p r:ZMod p) := by
    exact (ZMod.natCast_zmod_val (↑b : ZMod p)).symm.trans
      (congrArg (fun i : Nat => (i:ZMod p)) bv)
  refine ⟨a,b,hne,?_,?_⟩
  · unfold AllowedRatio
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with h|h|h
    · right
      right
      rw [Units.val_div_eq_div_val,ac,bc,h]
      simp [firstHole,secondHole,cast_sub_one (p:=p) (by omega),
        cast_sub_two (p:=p) (by omega),one_div]
    · left
      rw [Units.val_div_eq_div_val,ac,bc,h]
      simp [firstHole,secondHole,cast_sub_one (p:=p) (by omega)]
    · right
      left
      rw [Units.val_div_eq_div_val,ac,bc,h]
      simp [firstHole,secondHole]
  · intro x
    let v := (↑x : ZMod p).val
    have hv : v<p := ZMod.val_lt _
    have hv₀ : 0<v := by
      by_contra! e
      have hz : v=0 := by omega
      apply Units.ne_zero x
      calc
        (↑x : ZMod p)=(v:ZMod p) := (ZMod.natCast_zmod_val _).symm
        _=0 := by rw [hz,Nat.cast_zero]
    have hxa : v=firstHole p r ↔ x=a :=
      ⟨fun h => unit_val_inj (h.trans av.symm),fun h => by subst x; exact av⟩
    have hxb : v=secondHole p r ↔ x=b :=
      ⟨fun h => unit_val_inj (h.trans bv.symm),fun h => by subst x; exact bv⟩
    change (r+1≤v ∧ v≤r+(p-3)) ↔ _
    simpa only [ne_eq,hxa,hxb] using (interval_holes hp hr hv₀ hv)

/-- A column finset of cardinality p−3 has exactly two omitted units. -/
theorem column_holes {p : Nat} [Fact p.Prime] (hp : 7≤p)
    (X : Finset (ZMod p)ˣ) (hX : X.card=p-3) :
    ∃ c d : (ZMod p)ˣ, c≠d ∧ ∀ x : (ZMod p)ˣ, x∈X ↔ x≠c ∧ x≠d := by
  classical
  have hc : (Xᶜ).card=2 := by
    rw [Finset.card_compl,ZMod.card_units p,hX]
    omega
  obtain ⟨c,d,hcd,hpair⟩ := Finset.card_eq_two.mp hc
  refine ⟨c,d,hcd,fun x => ?_⟩
  have hz : x∈Xᶜ ↔ x=c ∨ x=d := by
    rw [hpair]
    simp
  constructor
  · intro h
    refine ⟨fun e => ?_,fun e => ?_⟩
    · exact (Finset.mem_compl.mp (hz.mpr (Or.inl e))) h
    · exact (Finset.mem_compl.mp (hz.mpr (Or.inr e))) h
  · rintro ⟨h₁,h₂⟩
    by_contra h
    exact ((hz.mp (Finset.mem_compl.mpr h)).elim h₁ h₂)

private def restrictEquiv {U : Type*} {P Q : U → Prop} (h : ∀ x, P x↔Q x) :
    {x : U // P x} ≃ {x : U // Q x} where
  toFun x := ⟨x.val,(h x.val).mp x.property⟩
  invFun x := ⟨x.val,(h x.val).mpr x.property⟩
  left_inv x := Subtype.ext rfl
  right_inv x := Subtype.ext rfl

/-- Finite rainbow bijection on the interval and the actual column
finset, conditional only on the stated two-hole unit-board theorem. -/
theorem interval_matching {p r : Nat} [Fact p.Prime] (hp : 7≤p)
    (hr : r+(p-3)≤p-1) (X : Finset (ZMod p)ˣ) (hX : X.card=p-3)
    (boards : ∀ a b c d : (ZMod p)ˣ, a≠b → c≠d → AllowedRatio a b →
      Matching (·*·) a b c d) :
    ∃ f : Interval p r → Columns X, Function.Bijective f ∧
      Function.Injective (fun x => x.val*(f x).val) := by
  obtain ⟨a,b,hab,hratio,hR⟩ := interval_row_holes hp hr
  obtain ⟨c,d,hcd,hC⟩ := column_holes hp X hX
  obtain ⟨f,hf,hcolour⟩ := boards a b c d hab hcd hratio
  let R : Interval p r ≃ Complement a b := restrictEquiv hR
  let C : Columns X ≃ Complement c d := restrictEquiv hC
  let g := R.trans ((Equiv.ofBijective f hf).trans C.symm)
  refine ⟨g,g.bijective,?_⟩
  intro x y e
  apply R.injective
  apply hcolour
  change x.val*(g x).val=y.val*(g y).val
  exact e

#print axioms interval_row_holes
#print axioms column_holes
#print axioms interval_matching

end DensePrime.PrimeIntervalTwoHole
