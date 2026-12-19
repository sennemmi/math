import DensePrimeOddIndexCyclicBlock
import DensePrimeProjectionNormalization
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card

/-! Concrete cyclic odd-index lift. The kernel need not be a direct
factor, and the two absent colours in it follow from a finite bijection
with an option for each removed row, rather than a matching assumption. -/
namespace DensePrime.OddIndexCyclicLift

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization
open DensePrime.OddIndexUnion DensePrime.OddIndexCyclicBlock

variable {G : Type*} [AddCommGroup G]

private theorem graph_of_index {I : Type*} (r c : I → G)
    (ri : Function.Injective r) (ci : Function.Injective c)
    (zi : Function.Injective fun i => r i+c i)
    (R C : G → Prop) (rs : ∀ x, R x ↔ ∃ i, r i=x) (cs : ∀ y, C y ↔ ∃ i, c i=y) :
    RainbowGraph R C (fun x y => ∃ i, r i=x ∧ c i=y) := by
  constructor
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨(rs _).mpr ⟨i,rfl⟩,(cs _).mpr ⟨i,rfl⟩⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (rs _).mp hx
    refine ⟨c i,⟨i,rfl,rfl⟩,?_⟩
    rintro y ⟨j,e,rfl⟩
    rw [ri e]
  · intro y hy
    obtain ⟨i,rfl⟩ := (cs _).mp hy
    refine ⟨r i,⟨i,rfl,rfl⟩,?_⟩
    rintro x ⟨j,rfl,e⟩
    rw [ci e]
  · rintro _ _ _ _ ⟨i,rfl,rfl⟩ ⟨j,rfl,rfl⟩ e
    rw [zi e]
    exact ⟨rfl,rfl⟩

private noncomputable def complementPlus {X : Type*} [DecidableEq X] (a b : X) (hab : a≠b) :
    Complement a b ⊕ Bool ≃ X where
  toFun := fun z => match z with
    | .inl x => x.val
    | .inr k => if k then a else b
  invFun x := if h₁ : x=a then .inr true else if h₂ : x=b then .inr false else .inl ⟨x,h₁,h₂⟩
  left_inv := by
    intro z
    cases z with
    | inl x => simp [x.property.1,x.property.2]
    | inr b => cases b <;> simp [Ne.symm hab]
  right_inv := by
    intro x
    by_cases xa : x=a
    · simp [xa]
    · by_cases xb : x=b <;> simp [xa,xb,Ne.symm hab]

/-- A rainbow assignment on an exactly two-point complement misses two
actual, distinct colours. No list of candidate colours is required. -/
theorem exists_two_unused {X : Type*} [Fintype X] [DecidableEq X] {a b : X} (hab : a≠b)
    (f : Complement a b → X) (hf : Function.Injective f) :
    ∃ z w : X, z≠w ∧ (∀ x, f x≠z) ∧ ∀ x, f x≠w := by
  classical
  have hcard : Fintype.card X=Fintype.card (Complement a b)+2 := by
    have H := Fintype.card_congr (complementPlus a b hab)
    rw [Fintype.card_sum, Fintype.card_bool] at H
    exact H.symm
  let Y := Finset.univ.image f
  have hY : Y.card=Fintype.card (Complement a b) := by
    dsimp only [Y]
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ]
  let M : Finset X := Finset.univ \ Y
  have hM : M.card=2 := by
    dsimp only [M]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y),Finset.card_univ,hcard,hY]
    omega
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<M.card)
  have hE : (M.erase z).card=1 := by rw [Finset.card_erase_of_mem hz,hM]
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by omega : 0<(M.erase z).card)
  have hw' := Finset.mem_erase.mp hw
  have nm {y : X} (hy : y∈M) (x : Complement a b) : f x≠y := by
    have hnot := (Finset.mem_sdiff.mp hy).2
    intro H
    exact hnot (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,H⟩)
  exact ⟨z,w,hw'.1.symm,nm hz,nm hw'.2⟩

/-- Multiplication by the index embeds the cyclic group of the kernel
into the full group; a value lift gives the well-defined additive map. -/
def embed (g h : Nat) [NeZero (2*h)] : ZMod (2*h) →+ ZMod (g*(2*h)) where
  toFun x := ((g*x.val:Nat):ZMod (g*(2*h)))
  map_zero' := by simp
  map_add' x y := by
    simp only [ZMod.val_add,←Nat.cast_add,←Nat.mul_add]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact Nat.ModEq.mul_left' g (Nat.mod_modEq (x.val+y.val) (2*h))

def quotient (g h : Nat) : ZMod (g*(2*h)) →+* ZMod g := reduce (dvd_mul_right g (2*h))

private theorem emb_inj {g h : Nat} (hg : 0<g) (hh : 0<h) [NeZero (2*h)] :
    Function.Injective (embed g h) := by
  letI : NeZero (g*(2*h)) := ⟨Nat.ne_of_gt (Nat.mul_pos hg (by omega))⟩
  intro x y H
  have X : g*x.val<g*(2*h) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hg
  have Y : g*y.val<g*(2*h) := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt y) hg
  have he := congrArg ZMod.val H
  change (((g*x.val:Nat):ZMod (g*(2*h)))).val=(((g*y.val:Nat):ZMod (g*(2*h)))).val at he
  rw [ZMod.val_natCast_of_lt X,ZMod.val_natCast_of_lt Y] at he
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hg he)

private theorem quot_onto {g h : Nat} (hg : 0<g) : Function.Surjective (quotient g h) := by
  letI : NeZero g := ⟨Nat.ne_of_gt hg⟩
  intro x
  exact ⟨(x.val:ZMod (g*(2*h))), (map_natCast (quotient g h) x.val).trans (ZMod.natCast_zmod_val x)⟩

private theorem kernel_exact {g h : Nat} (hg : 0<g) (hh : 0<h) [NeZero (2*h)]
    (x : ZMod (g*(2*h))) : quotient g h x=0 ↔ ∃ w, embed g h w=x := by
  letI : NeZero (g*(2*h)) := ⟨Nat.ne_of_gt (Nat.mul_pos hg (by omega))⟩
  constructor
  · intro H
    have H' : (x.val:ZMod g)=0 := (reduce_val _ x).symm.trans H
    obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp H'
    have hx : x.val<g*(2*h) := ZMod.val_lt x
    have hk' : k<2*h := (Nat.lt_of_mul_lt_mul_left (by rwa [←hk] : g*k<g*(2*h)))
    refine ⟨(k:ZMod (2*h)),?_⟩
    change ((g*(k:ZMod (2*h)).val:Nat):ZMod (g*(2*h)))=x
    rw [ZMod.val_natCast_of_lt hk',←hk,ZMod.natCast_zmod_val]
  · rintro ⟨w,rfl⟩
    change quotient g h ((g*w.val:Nat):ZMod (g*(2*h)))=0
    rw [map_natCast,Nat.cast_mul,ZMod.natCast_self,zero_mul]

/-- Lift two holes in an even cyclic group through every odd index.
The source matching may be any verified two-hole construction. -/
theorem cyclic_two_hole {m h : Nat} (hm : 0<m) (hh : 0<h) (A C : ZMod (2*h))
    (ha : A≠0) (H : Matching (·+·) 0 A 0 C) :
    letI : NeZero (2*h) := ⟨by omega⟩
    Matching (·+·) 0 (embed (2*m+1) h A) 0 (embed (2*m+1) h C) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  let g := 2*m+1
  let e := embed g h
  let q := quotient g h
  have hg : 0<g := by dsimp [g]; omega
  have hi : Function.Injective e := emb_inj hg hh
  have ker : ∀ x : ZMod (g*(2*h)), q x=0 ↔ ∃ w, e w=x := kernel_exact hg hh
  have qe (x : ZMod (2*h)) : q (e x)=0 := (ker _).mpr ⟨x,rfl⟩
  obtain ⟨f,hfb,hfr⟩ := H
  have hA' : (0:ZMod (2*h))≠A := ha.symm
  let r : Complement (0:ZMod (2*h)) A → ZMod (g*(2*h)) := fun x => e x.val
  let c : Complement (0:ZMod (2*h)) A → ZMod (g*(2*h)) := fun x => e (f x).val
  let R : ZMod (g*(2*h)) → Prop := fun x => x≠0 ∧ x≠e A
  let C' : ZMod (g*(2*h)) → Prop := fun y => y≠0 ∧ y≠e C
  let E : ZMod (g*(2*h)) → ZMod (g*(2*h)) → Prop := fun x y => ∃ i, r i=x ∧ c i=y
  have row {B : ZMod (2*h)} (x : ZMod (g*(2*h))) :
      (q x=0 ∧ x≠0 ∧ x≠e B) ↔ ∃ i : Complement (0:ZMod (2*h)) B, e i.val=x := by
    constructor
    · rintro ⟨hx,h₀,hB⟩
      obtain ⟨w,hw⟩ := (ker _).mp hx
      have h₁ : w≠0 := by intro H'; apply h₀; rw [←hw,H',map_zero]
      have h₂ : w≠B := by intro H'; exact hB (hw.symm.trans (congrArg e H'))
      exact ⟨⟨w,h₁,h₂⟩,hw⟩
    · rintro ⟨i,rfl⟩
      exact ⟨qe _,fun H' => i.property.1 (hi (H'.trans e.map_zero.symm)),
        fun H' => i.property.2 (hi H')⟩
  have Hc : RainbowGraph (fun x => q x=0 ∧ R x) (fun y => q y=0 ∧ C' y) E := by
    refine graph_of_index r c (fun _ _ H' => Subtype.ext (hi H')) (fun _ _ H' => hfb.1 (Subtype.ext (hi H'))) ?_
      (fun x => q x=0 ∧ R x) (fun y => q y=0 ∧ C' y) ?_ ?_
    · intro x y HE
      change e x.val+e (f x).val=e y.val+e (f y).val at HE
      rw [←map_add,←map_add] at HE
      exact hfr (hi HE)
    · exact fun x => row x
    · intro y
      rw [show (q y=0 ∧ C' y)=(q y=0 ∧ y≠0 ∧ y≠e C) by rfl,row]
      constructor
      · rintro ⟨i,hi'⟩
        obtain ⟨x,hx⟩ := hfb.2 i
        exact ⟨x,by dsimp [c]; rw [hx,hi']⟩
      · rintro ⟨i,hi'⟩
        exact ⟨f i,hi'⟩
  obtain ⟨z,w,hzw,hz,hw⟩ := exists_two_unused hA' (fun x => x.val+(f x).val) hfr
  have unused {z : ZMod (2*h)} (hz : ∀ i : Complement (0:ZMod (2*h)) A, i.val+(f i).val≠z) :
      ¬ColourUsed E (e z) := by
    rintro ⟨_,_,⟨i,rfl,rfl⟩,H'⟩
    change e i.val+e (f i).val=e z at H'
    rw [←map_add] at H'
    exact hz i (hi H')
  obtain ⟨F,HF⟩ := extend hm q (quot_onto hg) (e (h:ZMod (2*h))) (e z) (e w)
    (qe _) (qe _) (qe _) (fun H' => hzw (hi H')) R C' E Hc (unused hz) (unused hw)
    (fibre_one_hole hh q.toAddMonoidHom e hi ker)
  have iffR (x : ZMod (g*(2*h))) : (q x=0 → R x) ↔ R x := by
    constructor
    · intro H'
      exact ⟨fun ee => (H' (by rw [ee,map_zero])).1 ee,fun ee => (H' (ee ▸ qe A)).2 ee⟩
    · exact fun h _ => h
  have iffC (x : ZMod (g*(2*h))) : (q x=0 → C' x) ↔ C' x := by
    constructor
    · intro H'
      exact ⟨fun ee => (H' (by rw [ee,map_zero])).1 ee,fun ee => (H' (ee ▸ qe C)).2 ee⟩
    · exact fun h _ => h
  apply graph_matching (E:=F)
  constructor
  · intro x y HE
    exact ⟨(iffR x).mp (HF.allowed HE).1,(iffC y).mp (HF.allowed HE).2⟩
  · exact fun hx => HF.row ((iffR _).mpr hx)
  · exact fun hy => HF.col ((iffC _).mpr hy)
  · exact HF.colour

#print axioms exists_two_unused
#print axioms cyclic_two_hole

end DensePrime.OddIndexCyclicLift
