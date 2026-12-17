import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

namespace SunDistinctPowers.ShiftedBlocks

/-- Once each of finitely many patterns has its own nonzero integer
obstruction, take one bound so that all obstructions are units mod d. -/
theorem uniform_coprime {E : Type*} [Fintype E] (b : E → ℕ)
    (hb : ∀ e, 0 < b e) :
    ∃ B : ℕ, ∀ d : ℕ, B < d.minFac → ∀ e, Nat.Coprime (b e) d := by
  classical
  refine ⟨Finset.univ.sup b, ?_⟩
  intro d hd e
  have hle : b e ≤ Finset.univ.sup b := Finset.le_sup (Finset.mem_univ e)
  by_contra hn
  have hne : (Nat.gcd (b e) d) ≠ 1 := hn
  have hpos : 0 < Nat.gcd (b e) d := Nat.gcd_pos_of_pos_left d (hb e)
  have hg2 : 2 ≤ Nat.gcd (b e) d := by omega
  have hdg := Nat.minFac_le_of_dvd hg2 (Nat.gcd_dvd_right (b e) d)
  have hgb := Nat.le_of_dvd (hb e) (Nat.gcd_dvd_left (b e) d)
  omega

/-- Extract one colliding pair per permutation from failure of any injective
assignment; this finite type of functions is what the bound ranges over. -/
theorem collision_pattern {I T : Type*} (v : Equiv.Perm I → I → T)
    (hbad : ∀ σ, ¬ Function.Injective (v σ)) :
    ∃ e : Equiv.Perm I → I × I, ∀ σ, (e σ).1 ≠ (e σ).2 ∧
      v σ (e σ).1 = v σ (e σ).2 := by
  classical
  have he : ∀ σ, ∃ i j, i ≠ j ∧ v σ i = v σ j := by
    intro σ
    have h := hbad σ
    unfold Function.Injective at h
    push_neg at h
    obtain ⟨i,j,he,hn⟩ := h
    exact ⟨i,j,hn,he⟩
  choose i j hi hj using he
  exact ⟨fun σ => (i σ,j σ), fun σ => ⟨hi σ,hj σ⟩⟩

#print axioms uniform_coprime
#print axioms collision_pattern

end SunDistinctPowers.ShiftedBlocks

namespace SunDistinctPowers.ShiftedBlocks

/-- The integers inverted in a characteristic-zero collision-pattern argument. -/
def integerDenominators (R : Type*) [CommRing R] : Submonoid R :=
  (nonZeroDivisors ℤ).map (Int.castRingHom R).toMonoidHom

/-- If two localized labels coincide, one nonzero integer already
identifies them before localization. No bound or injectivity of the
original localization map is assumed. -/
theorem integer_obstruction_of_localized_eq
    {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M']
    (f : M →ₗ[R] M') [IsLocalizedModule (integerDenominators R) f]
    {x y : M} (h : f x = f y) :
    ∃ z : ℤ, z ≠ 0 ∧ (z : R) • x = (z : R) • y := by
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (S := integerDenominators R) (f := f)).mp h
  rcases c.property with ⟨z, hz, hz'⟩
  have hn : z ≠ 0 := by
    intro h0
    subst z
    have h1 := hz.1 1 (by simp)
    exact one_ne_zero h1
  refine ⟨z, hn, ?_⟩
  change (z : R) = (c : R) at hz'
  rw [hz']
  exact hc

#print axioms integer_obstruction_of_localized_eq
end SunDistinctPowers.ShiftedBlocks

namespace SunDistinctPowers.ShiftedBlocks

section CollisionModule
variable {R I : Type*} [CommRing R]

/-- One relation in the free module on the input labels. -/
noncomputable def collisionRelation (w : I → R) (E : Equiv.Perm I → I × I)
    (σ : Equiv.Perm I) : I →₀ R :=
  w (E σ).1 • Finsupp.single (σ (E σ).1) 1 -
    w (E σ).2 • Finsupp.single (σ (E σ).2) 1

noncomputable def collisionRelations (w : I → R) (E : Equiv.Perm I → I × I) :
    Submodule R (I →₀ R) :=
  Submodule.span R (Set.range (collisionRelation w E))

abbrev CollisionModule (w : I → R) (E : Equiv.Perm I → I × I) :=
  (I →₀ R) ⧸ collisionRelations w E

noncomputable def universalLabel (w : I → R) (E : Equiv.Perm I → I × I)
    (i : I) : CollisionModule w E :=
  (collisionRelations w E).mkQ (Finsupp.single i 1)

/-- Every designated collision is a genuine equation in the quotient. -/
theorem universal_collision (w : I → R) (E : Equiv.Perm I → I × I)
    (σ : Equiv.Perm I) :
    w (E σ).1 • universalLabel w E (σ (E σ).1) =
    w (E σ).2 • universalLabel w E (σ (E σ).2) := by
  have hp : collisionRelation w E σ ∈ collisionRelations w E :=
    Submodule.subset_span ⟨σ,rfl⟩
  have hk : collisionRelation w E σ ∈ LinearMap.ker (collisionRelations w E).mkQ := by
    rwa [Submodule.ker_mkQ]
  have hz := LinearMap.mem_ker.mp hk
  exact sub_eq_zero.mp (by simpa only [collisionRelation, universalLabel,
    map_sub, map_smul] using hz)

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Any assignment realizing the pattern factors through its universal
collision module, allowing integer obstructions to specialize. -/
theorem collision_realizes (w : I → R) (E : Equiv.Perm I → I × I)
    (x : I → M)
    (h : ∀ σ, w (E σ).1 • x (σ (E σ).1) = w (E σ).2 • x (σ (E σ).2)) :
    ∃ f : CollisionModule w E →ₗ[R] M, ∀ i, f (universalLabel w E i) = x i := by
  let g : (I →₀ R) →ₗ[R] M := Finsupp.linearCombination R x
  have hg : collisionRelations w E ≤ LinearMap.ker g :=
    Submodule.span_le.mpr (by
      rintro _ ⟨σ,rfl⟩
      change g (collisionRelation w E σ) = 0
      rw [collisionRelation, map_sub, map_smul, map_smul]
      simpa [g] using sub_eq_zero.mpr (h σ))
  refine ⟨(collisionRelations w E).liftQ g hg, ?_⟩
  intro i
  change g (Finsupp.single i 1) = x i
  simp [g]

end CollisionModule

#print axioms universal_collision
#print axioms collision_realizes
end SunDistinctPowers.ShiftedBlocks

namespace SunDistinctPowers.ShiftedBlocks

/-- The only outstanding input to this transfer is collision-free matching
in the localized characteristic-zero module. From it, the original module
has a nonzero integer obstruction identifying distinct labels. -/
theorem pattern_integer_obstruction {R I : Type*} [CommRing R]
    (w : I → R) (E : Equiv.Perm I → I × I)
    (hne : ∀ σ, (E σ).1 ≠ (E σ).2)
    (hmatch : ∀ x : I → LocalizedModule (integerDenominators R) (CollisionModule w E),
      Function.Injective x →
      ∃ σ : Equiv.Perm I, Function.Injective (fun i => w i • x (σ i))) :
    ∃ i j : I, i ≠ j ∧ ∃ z : ℤ, z ≠ 0 ∧
      (z : R) • universalLabel w E i = (z : R) • universalLabel w E j := by
  classical
  let f := LocalizedModule.mkLinearMap (integerDenominators R) (CollisionModule w E)
  let x : I → LocalizedModule (integerDenominators R) (CollisionModule w E) :=
    fun i => f (universalLabel w E i)
  have hn : ¬ Function.Injective x := by
    intro hx
    obtain ⟨σ,hσ⟩ := hmatch x hx
    apply hne σ
    apply hσ
    have he := congrArg f (universal_collision w E σ)
    simpa only [x, map_smul] using he
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨i,j,hij,hnij⟩ := hn
  exact ⟨i,j,hnij,integer_obstruction_of_localized_eq f hij⟩

#print axioms pattern_integer_obstruction
end SunDistinctPowers.ShiftedBlocks


namespace SunDistinctPowers.ShiftedBlocks

/-- A uniform integer bound propagates matching from all the localized
pattern modules to any specialization in which the relevant integers act
injectively. This isolates the exact remaining ring-specific interface. -/
theorem uniform_matching_of_localized
    {R I : Type*} [CommRing R] [Fintype I] (w : I → R)
    (hmatch : ∀ E : Equiv.Perm I → I × I,
      (∀ σ, (E σ).1 ≠ (E σ).2) →
      ∀ x : I → LocalizedModule (integerDenominators R) (CollisionModule w E),
        Function.Injective x →
        ∃ σ : Equiv.Perm I, Function.Injective (fun i => w i • x (σ i))) :
    ∃ B : ℕ, ∀ d : ℕ, B < d.minFac →
      ∀ (M : Type*) [AddCommGroup M] [Module R M]
        (x : I → M), Function.Injective x →
        (∀ z : ℤ, Nat.Coprime z.natAbs d →
          Function.Injective (fun y : M => (z:R) • y)) →
        ∃ σ : Equiv.Perm I, Function.Injective (fun i => w i • x (σ i)) := by
  classical
  let E₀ := {E : Equiv.Perm I → I × I // ∀ σ, (E σ).1 ≠ (E σ).2}
  have ob (E : E₀) := pattern_integer_obstruction w E.val E.property
    (hmatch E.val E.property)
  choose i j hij z hz he using ob
  obtain ⟨B,hB⟩ := uniform_coprime (fun E => (z E).natAbs)
    (fun E => Int.natAbs_pos.mpr (hz E))
  refine ⟨B,?_⟩
  intro d hd M _ _ x hx hunit
  by_contra hn
  have bad : ∀ σ : Equiv.Perm I, ¬ Function.Injective (fun i => w i • x (σ i)) :=
    fun σ h => hn ⟨σ,h⟩
  obtain ⟨E,hE⟩ := collision_pattern _ bad
  let e : E₀ := ⟨E,fun σ => (hE σ).1⟩
  obtain ⟨f,hf⟩ := collision_realizes w E x (fun σ => (hE σ).2)
  have v := congrArg f (he e)
  simp only [map_smul] at v
  change (z e : R) • f (universalLabel w E (i e)) =
    (z e : R) • f (universalLabel w E (j e)) at v
  rw [hf (i e), hf (j e)] at v
  exact hij e (hx ((hunit (z e) (hB d hd e)) v))

#print axioms uniform_matching_of_localized
end SunDistinctPowers.ShiftedBlocks


namespace SunDistinctPowers.ShiftedBlocks

/-- Either sign of a nonzero obstruction is cancellable after
specialization at a relatively prime modulus. -/
theorem isUnit_intCast_of_coprime (d : ℕ) (z : ℤ)
    (h : Nat.Coprime z.natAbs d) : IsUnit (z : ZMod d) := by
  cases z with
  | ofNat n =>
    change IsUnit (((n : ℕ) : ℤ) : ZMod d)
    rw [Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime n d).mpr h
  | negSucc n =>
    have h' : IsUnit ((n+1 : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (n+1) d).mpr h
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using h'.neg

#print axioms isUnit_intCast_of_coprime
end SunDistinctPowers.ShiftedBlocks

namespace SunDistinctPowers.ShiftedBlocks

/-- Specialize the uniform transfer to a ring evaluation into ZMod d.
The same bound works for every evaluation respecting the integer scalars. -/
theorem zmod_matching_of_localized
    {R I : Type} [CommRing R] [Fintype I] (w : I → R)
    (hmatch : ∀ E : Equiv.Perm I → I × I,
      (∀ σ, (E σ).1 ≠ (E σ).2) →
      ∀ x : I → LocalizedModule (integerDenominators R) (CollisionModule w E),
        Function.Injective x →
        ∃ σ : Equiv.Perm I, Function.Injective (fun i => w i • x (σ i))) :
    ∃ B : ℕ, ∀ d : ℕ, B < d.minFac →
      ∀ (ev : R →+* ZMod d) (x : I → ZMod d), Function.Injective x →
        ∃ σ : Equiv.Perm I, Function.Injective (fun i => ev (w i) * x (σ i)) := by
  obtain ⟨B,hB⟩ := uniform_matching_of_localized w hmatch
  refine ⟨B,?_⟩
  intro d hd ev x hx
  letI : Module R (ZMod d) := Module.compHom (ZMod d) ev
  have hI (z : ℤ) (hz : Nat.Coprime z.natAbs d) :
      Function.Injective (fun y : ZMod d => (z:R) • y) := by
    intro a b hab
    change ev (z : R)*a = ev (z : R)*b at hab
    rw [map_intCast] at hab
    exact (isUnit_intCast_of_coprime d z hz).mul_left_cancel hab
  exact hB d hd (ZMod d) x hx hI

#print axioms zmod_matching_of_localized
end SunDistinctPowers.ShiftedBlocks


