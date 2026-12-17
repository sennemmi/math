import CharZeroModule
import ShiftedBlocks
import Mathlib.RingTheory.Localization.FractionRing

namespace SunDistinctPowers.ShiftedRational
open Polynomial
open CharZeroModule ShiftedBlocks

abbrev IntegralRing (m : ℕ) := BlockRing (integerOffsets m)

abbrev IntegerLocalizedRing (R : Type*) [CommRing R] :=
  Localization (integerDenominators R)

/-- Rational coefficients can be sent into the integer localization
by the universal property of the fraction field of the integers. -/
noncomputable def rationalCoefficients (R : Type*) [CommRing R] :
    ℚ →+* IntegerLocalizedRing R :=
  IsLocalization.lift (M:=nonZeroDivisors ℤ) (S:=ℚ)
    (g:=Int.castRingHom (IntegerLocalizedRing R)) (by
      intro z
      have hz : ((z : ℤ) : R) ∈ integerDenominators R := ⟨z.val,z.property,rfl⟩
      have h := IsLocalization.map_units (IntegerLocalizedRing R)
        (⟨((z:ℤ):R),hz⟩ : integerDenominators R)
      change IsUnit ((z : ℤ) : IntegerLocalizedRing R)
      change IsUnit (algebraMap R (IntegerLocalizedRing R) ((z : ℤ) : R)) at h
      simpa only [map_intCast] using h)

def rationalOffsets (m : ℕ) (i : Fin m) : ℚ := (integerOffsets m i : ℚ)

noncomputable def integralWeight (m : ℕ) (i : Fin m) : IntegralRing m :=
  algebraMap ℤ[X] (IntegralRing m) (X+C (integerOffsets m i))

noncomputable def localX (m : ℕ) : IntegerLocalizedRing (IntegralRing m) :=
  algebraMap (IntegralRing m) _ (algebraMap ℤ[X] (IntegralRing m) X)

noncomputable def rationalPolyEval (m : ℕ) :
    ℚ[X] →+* IntegerLocalizedRing (IntegralRing m) :=
  Polynomial.eval₂RingHom (rationalCoefficients (IntegralRing m)) (localX m)

theorem rationalPolyEval_weight (m : ℕ) (i : Fin m) :
    rationalPolyEval m (X+C (rationalOffsets m i)) =
      algebraMap (IntegralRing m) _ (integralWeight m i) := by
  simp [rationalPolyEval, localX, integralWeight, rationalOffsets, map_add, map_intCast]

/-- No identification of the iterated localization is needed: this
one-way homomorphism suffices to restrict scalars on the localized module. -/
noncomputable def rationalBlockMap (m : ℕ) :
    BlockRing (rationalOffsets m) →+* IntegerLocalizedRing (IntegralRing m) :=
  liftBlock (rationalOffsets m) (rationalPolyEval m) (fun i => by
    rw [rationalPolyEval_weight]
    exact IsUnit.map _ (weight_isUnit (integerOffsets m) i))

theorem rationalBlockMap_weight (m : ℕ) (i : Fin m) :
    rationalBlockMap m
      (algebraMap ℚ[X] (BlockRing (rationalOffsets m)) (X+C (rationalOffsets m i))) =
      algebraMap (IntegralRing m) _ (integralWeight m i) := by
  unfold rationalBlockMap
  rw [liftBlock_apply,rationalPolyEval_weight]

#print axioms rationalPolyEval_weight
#print axioms rationalBlockMap_weight
end SunDistinctPowers.ShiftedRational

namespace SunDistinctPowers.ShiftedRational
open Polynomial
open CharZeroModule ShiftedBlocks

/-- Transfer the rational block matching property to arbitrary modular
short blocks, via a single coefficient map and restriction of scalars. -/
theorem shifted_blocks_from_rational (m : ℕ)
    (hCZ : ∀ (M : Type) [AddCommGroup M] [Module (BlockRing (rationalOffsets m)) M],
      ∀ x : Fin m → M, Function.Injective x →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i =>
          (algebraMap ℚ[X] (BlockRing (rationalOffsets m)) (X+C (rationalOffsets m i))) • x (σ i))) :
    ∃ B : ℕ, ∀ d r : ℕ, B < d.minFac →
      (∀ i : Fin m, Nat.Coprime (r+i.val+1) d) →
      ∀ x : Fin m → ZMod d, Function.Injective x →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i =>
          (r+(i.val:ZMod d)+1) * x (σ i)) := by
  have hlocal (E : Equiv.Perm (Fin m) → Fin m × Fin m)
      (_ : ∀ σ, (E σ).1 ≠ (E σ).2) :
      ∀ x : Fin m → LocalizedModule (integerDenominators (IntegralRing m))
        (CollisionModule (integralWeight m) E), Function.Injective x →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => integralWeight m i • x (σ i)) := by
    intro x hx
    let R := IntegralRing m
    let L := IntegerLocalizedRing R
    let U := LocalizedModule (integerDenominators R) (CollisionModule (integralWeight m) E)
    letI : Module (BlockRing (rationalOffsets m)) U := Module.compHom U (rationalBlockMap m)
    obtain ⟨σ,hσ⟩ := hCZ U x hx
    refine ⟨σ,?_⟩
    intro i j hij
    apply hσ
    have hact (k : Fin m) (y : U) :
        (algebraMap ℚ[X] (BlockRing (rationalOffsets m))
          (X+C (rationalOffsets m k))) • y = integralWeight m k • y := by
      let q := algebraMap ℚ[X] (BlockRing (rationalOffsets m)) (X+C (rationalOffsets m k))
      have hfcomp (b : BlockRing (rationalOffsets m)) (v : U) :
          (letI : Module (BlockRing (rationalOffsets m)) U :=
            Module.compHom U (rationalBlockMap m); b • v) =
          (rationalBlockMap m b : L) • v := rfl
      calc
        q • y = (rationalBlockMap m q : L) • y := hfcomp q y
        _ = integralWeight m k • y := by
          rw [show rationalBlockMap m q = algebraMap R L (integralWeight m k) from rationalBlockMap_weight m k]
          exact IsScalarTower.algebraMap_smul L (integralWeight m k) y
    change (algebraMap ℚ[X] (BlockRing (rationalOffsets m))
          (X+C (rationalOffsets m i))) • x (σ i) =
      (algebraMap ℚ[X] (BlockRing (rationalOffsets m))
          (X+C (rationalOffsets m j))) • x (σ j)
    simpa only [hact] using hij
  obtain ⟨B,hB⟩ := zmod_matching_of_localized (integralWeight m) hlocal
  refine ⟨B,?_⟩
  intro d r hd hc x hx
  have hu (i : Fin m) : IsUnit (r+(i.val:ZMod d)+1) := by
    simpa only [Nat.cast_add,Nat.cast_one] using (ZMod.isUnit_iff_coprime (r+i.val+1) d).mpr (hc i)
  obtain ⟨σ,hσ⟩ := hB d hd (shiftedEvaluation m d r hu) x hx
  exact ⟨σ, by simpa only [integralWeight,shiftedEvaluation_weight] using hσ⟩

#print axioms shifted_blocks_from_rational
end SunDistinctPowers.ShiftedRational




