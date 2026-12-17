import HallPaige
import CosetMoments
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Nat.Prime.Basic

/-! The Müyesser–Pokrovskiy input stays an explicit hypothesis. Only the
row set is constrained: the set of columns may be any set of the same size. -/
namespace SunDistinctPowers.HallPaigeExclusion

open SunDistinctPowers

private theorem cancelInImage {G U : Type*} [AddCommGroup G] [CommGroup U]
    (φ : G →+ Additive U) (g z : G) :
    (φ (-g)).toMul * (φ (g+z)).toMul = (φ z).toMul := by
  change (φ (-g) + φ (g+z)).toMul = (φ z).toMul
  rw [← map_add]
  simp

/-- Reinterpret the additive image of a subgroup as a subgroup of units. -/
private def unitImage {G U : Type*} [AddCommGroup G] [CommGroup U]
    (φ : G →+ Additive U) (H : AddSubgroup G) : Subgroup U where
  carrier := {z | Additive.ofMul z ∈ H.map φ}
  one_mem' := (H.map φ).zero_mem
  mul_mem' := fun h k => (H.map φ).add_mem h k
  inv_mem' := fun h => (H.map φ).neg_mem h

private theorem noCoset {G : Type} [AddCommGroup G] {p m : ℕ} [Fact p.Prime]
    (hm : 3 ≤ m) (hp : m+1 < p) (r : ZMod p)
    (φ : G →+ Additive (ZMod p)ˣ) (w : Fin m → G) (W X : Finset G)
    (hW : ∀ z, z ∈ W ↔ ∃ i, w i=z)
    (hu : ∀ i, ((φ (w i)).toMul : ZMod p) = r+(i.val : ZMod p)+1) :
    ¬ MPCosetException W X := by
  rintro ⟨k,hk,g₁,g₂,H,O,inst,fO,ho,he,ht,hx⟩
  apply SunPower.interval_not_unit_coset p m hm hp r (fun i => (φ (w i)).toMul) hu
    (unitImage φ H) (φ (-g₁)).toMul
  intro x
  constructor
  · rintro ⟨i,rfl⟩
    have hmH : g₁+w i ∈ H := by
      change g₁+w i ∈ (H : Set G)
      rw [←ht]
      exact ⟨w i,(hW _).mpr ⟨i,rfl⟩,rfl⟩
    refine ⟨⟨(φ (g₁+w i)).toMul,?_⟩,cancelInImage φ g₁ (w i)⟩
    exact ⟨g₁+w i,hmH,rfl⟩
  · rintro ⟨⟨t,ht'⟩,rfl⟩
    change Additive.ofMul t ∈ H.map φ at ht'
    obtain ⟨z,hz,hez⟩ := ht'
    have hz' : z ∈ translate g₁ (W : Set G) := ht ▸ hz
    obtain ⟨y,hy,rfl⟩ := hz'
    obtain ⟨i,rfl⟩ := (hW _).mp hy
    have hval : (φ (g₁+w i)).toMul = t := congrArg Additive.toMul hez
    refine ⟨i,?_⟩
    change (φ (w i)).toMul = (φ (-g₁)).toMul * t
    rw [←hval]
    exact (cancelInImage φ g₁ _).symm

private theorem noOmissions {G : Type} [AddCommGroup G] {p m : ℕ} [Fact p.Prime]
    (hm : 3 ≤ m) (hp : m ≤ p) (r : ZMod p)
    (φ : G →+ Additive (ZMod p)ˣ) (w : Fin m → G) (W X : Finset G)
    (hW : ∀ z, z ∈ W ↔ ∃ i, w i=z)
    (hu : ∀ i, ((φ (w i)).toMul : ZMod p) = r+(i.val : ZMod p)+1) :
    ¬ MPTwoOmissionsException W X := by
  rintro ⟨k,hk,g₁,g₂,H,a₁,a₂,b₁,b₂,⟨E⟩,ha,hb,hs,ht,hx⟩
  have fixed (i : Fin m) : g₁ + w i ∈ H := by
    have hmem : g₁+w i ∈ translate g₁ (W : Set G) :=
      ⟨w i,(hW _).mpr ⟨i,rfl⟩,rfl⟩
    rw [ht] at hmem
    exact hmem.1
  let f (i : Fin m) : ZMod p := (φ (g₁+w i)).toMul
  apply SunPower.interval_not_translated_two_torsion p m hm hp r
    ((φ (-g₁)).toMul : ZMod p) f
  · intro i
    rw [←hu i]
    exact congrArg Units.val (cancelInImage φ g₁ (w i)).symm
  · intro i
    let z : H := ⟨g₁+w i,fixed i⟩
    have hz : z+z=0 := by
      apply E.injective
      rw [map_add,map_zero]
      funext j
      exact (show ∀ t : ZMod 2, t+t=0 by decide) (E z j)
    have hG : (g₁+w i)+(g₁+w i)=0 := congrArg Subtype.val hz
    have hφ : φ (g₁+w i)+φ (g₁+w i) = 0 := by rw [←map_add,hG,map_zero]
    have hunit : (φ (g₁+w i)).toMul*(φ (g₁+w i)).toMul=1 := congrArg Additive.toMul hφ
    exact (pow_two (f i)).trans (congrArg Units.val hunit)

/-- The projected interval supplies the required cardinality as well. -/
private theorem intervalCard {G : Type} [AddCommGroup G] {p m : ℕ} (hp : m ≤ p)
    (r : ZMod p) (φ : G →+ Additive (ZMod p)ˣ) (w : Fin m → G) (W : Finset G)
    (hW : ∀ z, z∈W ↔ ∃ i, w i=z)
    (hu : ∀ i, ((φ (w i)).toMul : ZMod p)=r+(i.val:ZMod p)+1) : W.card=m := by
  classical
  have hi : Function.Injective w := by
    intro i j h
    apply SunPower.interval_mod_injective p m hp r
    change r+(i.val : ZMod p)+1 = r+(j.val : ZMod p)+1
    rw [←hu i,←hu j,h]
  have he : W=Finset.univ.image w := by ext z; simp [hW]
  rw [he,Finset.card_image_of_injective _ hi]
  simp

/-- The uniform threshold selected from the named external theorem,
not an unconditional numerical bound. -/
noncomputable def mpThreshold (hMP : MuyesserPokrovskiyThm14.{0}) : ℕ := Classical.choose hMP

/-- Any prime-field projection displaying the rows as a short interval
eliminates both exceptions in the original (unprojected) group. -/
theorem projected_interval_transversal
    (hMP : MuyesserPokrovskiyThm14.{0}) {G : Type} [AddCommGroup G]
    {p m : ℕ} [Fact p.Prime] (hm : 3 ≤ m) (hlarge : mpThreshold hMP ≤ m)
    (hp : m+1 < p) (r : ZMod p) (φ : G →+ Additive (ZMod p)ˣ)
    (w : Fin m → G) (W X : Finset G) (hW : ∀ z, z∈W ↔ ∃ i, w i=z)
    (hu : ∀ i, ((φ (w i)).toMul : ZMod p)=r+(i.val:ZMod p)+1) (hX : X.card=m) :
    HasTransversal W X := by
  have hc := intervalCard (by omega : m ≤ p) r φ w W hW hu
  obtain h|h|h := Classical.choose_spec hMP m hlarge G W X hc hX
  · exact h
  · exact (noCoset hm hp r φ w W X hW hu h).elim
  · exact (noOmissions hm (by omega) r φ w W X hW hu h).elim

abbrev UnitRows (d : ℕ) := Additive (ZMod d)ˣ

/-- The natural projection from units modulo d to units modulo any prime divisor p. -/
noncomputable def unitProjection {d p : ℕ} (h : p ∣ d) : UnitRows d →+ UnitRows p :=
  (Units.map (ZMod.castHom h (ZMod p)).toMonoidHom).toAdditive

/-- Actual rows in U(d); coprimality with all of d, not just the chosen
prime p, is necessary for these rows to be defined. -/
noncomputable def coefficient {d r m : ℕ} (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d)
    (i : Fin m) : UnitRows d := Additive.ofMul (ZMod.unitOfCoprime (r+i.val+1) (hc i))

noncomputable def coefficientSet {d r m : ℕ} (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d) :
    Finset (UnitRows d) := by
  classical
  exact Finset.univ.image (coefficient hc)

private theorem coefficientMem {d r m : ℕ} (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d)
    (z : UnitRows d) : z∈coefficientSet hc ↔ ∃ i, coefficient hc i=z := by
  classical
  simp [coefficientSet]

private theorem coefficientMod {d r m p : ℕ} (hd : p∣d)
    (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d) (i : Fin m) :
    ((unitProjection hd (coefficient hc i)).toMul : ZMod p)=(r:ZMod p)+(i.val:ZMod p)+1 := by
  change (ZMod.castHom hd (ZMod p)) (ZMod.unitOfCoprime (r+i.val+1) (hc i) : ZMod d) = _
  rw [ZMod.coe_unitOfCoprime, map_natCast]
  simp only [Nat.cast_add,Nat.cast_one]

/-- Stronger intermediate conclusion: both MP exception predicates fail
for every choice of column set X, even before specifying its size. -/
theorem coefficient_excludes_exceptions {d r m p : ℕ} [Fact p.Prime]
    (_hd : 1<d) (hdp : p∣d) (hm : 3 ≤ m) (hpm : r+m < p-1)
    (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d) (X : Finset (UnitRows d)) :
    ¬ MPCosetException (coefficientSet hc) X ∧ ¬ MPTwoOmissionsException (coefficientSet hc) X := by
  exact ⟨noCoset hm (by omega) (r:ZMod p) (unitProjection hdp) (coefficient hc) _ X
      (coefficientMem hc) (coefficientMod hdp hc),
    noOmissions hm (by omega) (r:ZMod p) (unitProjection hdp) (coefficient hc) _ X
      (coefficientMem hc) (coefficientMod hdp hc)⟩

/-- Conditional only on MP Theorem 1.4, as an ordinary explicit premise. -/
theorem coefficient_transversal (hMP : MuyesserPokrovskiyThm14.{0})
    {d r m p : ℕ} [Fact p.Prime] (_hd : 1<d) (hdp : p∣d)
    (hm : 3 ≤ m) (hlarge : mpThreshold hMP ≤ m) (hpm : r+m < p-1)
    (hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d) (X : Finset (UnitRows d))
    (hX : X.card=m) : HasTransversal (coefficientSet hc) X := by
  exact projected_interval_transversal hMP hm hlarge (by omega) (r : ZMod p)
    (unitProjection hdp) (coefficient hc) _ X (coefficientMem hc) (coefficientMod hdp hc) hX

/-- Convenient discharge of the unit side condition when the selected prime
is the least prime divisor, as in the manuscript's large-prime application. -/
theorem coprime_coefficients_of_minFac {d r m : ℕ} (h : r+m < d.minFac) (i : Fin m) :
    Nat.Coprime (r+i.val+1) d := by
  have hi := i.isLt
  exact (Nat.coprime_of_lt_minFac (by omega) (by omega : r+i.val+1 < d.minFac)).symm

theorem least_factor_transversal (hMP : MuyesserPokrovskiyThm14.{0}) {d r m : ℕ}
    (hd : 1<d) (hm : 3 ≤ m) (hlarge : mpThreshold hMP ≤ m) (h : r+m < d.minFac-1)
    (X : Finset (UnitRows d)) (hX : X.card=m) :
    HasTransversal (coefficientSet (coprime_coefficients_of_minFac
      (by omega : r+m < d.minFac))) X := by
  letI : Fact d.minFac.Prime := ⟨Nat.minFac_prime (by omega)⟩
  exact coefficient_transversal hMP hd (Nat.minFac_dvd d) hm hlarge h
    (coprime_coefficients_of_minFac (by omega : r+m < d.minFac)) X hX

#print axioms coefficient_excludes_exceptions
#print axioms projected_interval_transversal
#print axioms coefficient_transversal
#print axioms least_factor_transversal
end SunDistinctPowers.HallPaigeExclusion

