import Mathlib.Logic.Equiv.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic

namespace SunDistinctPowers.CharZeroModule

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If both orientations collide, the difference of the two weights
annihilates the sum of the two labels. -/
theorem weight_sub_smul_add {a b : R} {x y : M}
    (hxy : a • x = b • y) (hyx : a • y = b • x) :
    (a-b) • (x+y) = 0 := by
  rw [sub_smul, smul_add, smul_add, hxy, hyx, add_comm (b • y), sub_self]

/-- If the difference of the weights acts injectively, the same
double collision forces both x+y=0 and (a+b)•x=0. -/
theorem both_orientations {a b : R} {x y : M}
    (hinj : Function.Injective (fun z : M => (a-b) • z))
    (hxy : a • x = b • y) (hyx : a • y = b • x) :
    x+y=0 ∧ (a+b) • x=0 := by
  have h0 := weight_sub_smul_add hxy hyx
  have hsum : x+y=0 := hinj (h0.trans (smul_zero _).symm)
  have hy : y = -x := by
    calc
      y = -x+(x+y) := by abel
      _ = -x := by rw [hsum, add_zero]
  refine ⟨hsum, ?_⟩
  rw [hy, smul_neg] at hxy
  rw [add_smul, hxy, neg_add_cancel]

end

#print axioms weight_sub_smul_add
#print axioms both_orientations

end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- At most two distinct real offsets give one fixed squared modulus.
This remains true irrespective of multiplicities among the evaluated labels. -/
theorem no_three_offset_norms (z : ℂ) (a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₁ : Complex.normSq (z+(a:ℂ)) = Complex.normSq (z+(b:ℂ)))
    (h₂ : Complex.normSq (z+(a:ℂ)) = Complex.normSq (z+(c:ℂ))) : False := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, add_zero] at h₁ h₂
  have hF₁ : (a-b)*(2*z.re+a+b)=0 := by linarith only [show
      (a-b)*(2*z.re+a+b) =
        ((z.re+a)*(z.re+a)+z.im*z.im)-((z.re+b)*(z.re+b)+z.im*z.im) by ring, h₁]
  have hF₂ : (a-c)*(2*z.re+a+c)=0 := by linarith only [show
      (a-c)*(2*z.re+a+c) =
        ((z.re+a)*(z.re+a)+z.im*z.im)-((z.re+c)*(z.re+c)+z.im*z.im) by ring, h₂]
  have hb := (mul_eq_zero.mp hF₁).resolve_left (sub_ne_zero.mpr hab)
  have hc := (mul_eq_zero.mp hF₂).resolve_left (sub_ne_zero.mpr hac)
  exact hbc (by linarith)

#print axioms no_three_offset_norms
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- Two forbidden sums cannot exclude every perfect matching of K4.
The three displayed alternatives are its three perfect matchings. -/
theorem four_offsets (a b c d s t : ℚ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    (a+b ≠ s ∧ c+d ≠ s ∧ a+b ≠ t ∧ c+d ≠ t) ∨
    (a+c ≠ s ∧ b+d ≠ s ∧ a+c ≠ t ∧ b+d ≠ t) ∨
    (a+d ≠ s ∧ b+c ≠ s ∧ a+d ≠ t ∧ b+c ≠ t) := by
  by_contra hn
  have bad (p q : ℚ) (h : ¬ (p ≠ s ∧ q ≠ s ∧ p ≠ t ∧ q ≠ t)) :
      p=s ∨ q=s ∨ p=t ∨ q=t := by
    by_cases hp : p=s
    · exact Or.inl hp
    by_cases hq : q=s
    · exact Or.inr (Or.inl hq)
    by_cases hp' : p=t
    · exact Or.inr (Or.inr (Or.inl hp'))
    by_cases hq' : q=t
    · exact Or.inr (Or.inr (Or.inr hq'))
    exact (h ⟨hp,hq,hp',hq'⟩).elim
  let A := fun z : ℚ => a+b=z ∨ c+d=z
  let B := fun z : ℚ => a+c=z ∨ b+d=z
  let C := fun z : ℚ => a+d=z ∨ b+c=z
  have ab (z : ℚ) : A z → B z → False := by
    intro h h'
    rcases h with h|h <;> rcases h' with h'|h'
    · exact hbc (by linarith)
    · exact had (by linarith)
    · exact had (by linarith)
    · exact hbc (by linarith)
  have ac (z : ℚ) : A z → C z → False := by
    intro h h'
    rcases h with h|h <;> rcases h' with h'|h'
    · exact hbd (by linarith)
    · exact hac (by linarith)
    · exact hac (by linarith)
    · exact hbd (by linarith)
  have bc (z : ℚ) : B z → C z → False := by
    intro h h'
    rcases h with h|h <;> rcases h' with h'|h'
    · exact hcd (by linarith)
    · exact hab (by linarith)
    · exact hab (by linarith)
    · exact hcd (by linarith)
  have orGroup (p q : ℚ) (h : p=s ∨ q=s ∨ p=t ∨ q=t) :
      (p=s ∨ q=s) ∨ (p=t ∨ q=t) := by tauto
  have h₁ : A s ∨ A t := orGroup _ _ (bad (a+b) (c+d) (fun h => hn (Or.inl h)))
  have h₂ : B s ∨ B t := orGroup _ _ (bad (a+c) (b+d) (fun h => hn (Or.inr (Or.inl h))))
  have h₃ : C s ∨ C t := orGroup _ _ (bad (a+d) (b+c) (fun h => hn (Or.inr (Or.inr h))))
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rcases h₃ with h₃|h₃ <;>
    first | exact ab _ h₁ h₂ | exact ac _ h₁ h₃ | exact bc _ h₂ h₃

#print axioms four_offsets
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule
open Polynomial
open scoped BigOperators

section AwayBlock
variable {I A : Type*} [Fintype I] [CommRing A]

noncomputable def blockPolynomial (a : I → A) : A[X] :=
  ∏ i, (X + C (a i))

abbrev BlockRing (a : I → A) := Localization.Away (blockPolynomial a)

/-- Localizing at one product inverts each individual weight. -/
theorem weight_isUnit (a : I → A) (i : I) :
    IsUnit (algebraMap A[X] (BlockRing a) (X + C (a i))) := by
  classical
  apply IsLocalization.Away.isUnit_of_dvd (blockPolynomial a)
  exact Finset.dvd_prod_of_mem (fun j => (X + C (a j) : A[X])) (Finset.mem_univ i)

variable {B : Type*} [CommRing B]

/-- Evaluation extends through the same single localization whenever
every shifted weight has unit image. -/
noncomputable def liftBlock (a : I → A) (g : A[X] →+* B)
    (h : ∀ i, IsUnit (g (X + C (a i)))) : BlockRing a →+* B :=
  IsLocalization.Away.lift (blockPolynomial a) (by
    rw [blockPolynomial, map_prod]
    exact IsUnit.prod_univ_iff.mpr h)

theorem liftBlock_apply (a : I → A) (g : A[X] →+* B)
    (h : ∀ i, IsUnit (g (X + C (a i)))) (v : A[X]) :
    liftBlock a g h (algebraMap A[X] (BlockRing a) v) = g v := by
  exact IsLocalization.Away.lift_eq _ _ _

end AwayBlock

#print axioms weight_isUnit
#print axioms liftBlock_apply
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

section Orbits
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Using full unit orbits is sufficient: collisions cannot cross them,
and any unit multiple still evaluates nontrivially at a root. -/
def unitOrbit (x y : M) : Prop := ∃ u : Rˣ, (u : R) • x = y

theorem unitOrbit_refl (x : M) : unitOrbit (R:=R) x x :=
  ⟨1, by simp⟩

theorem unitOrbit_symm {x y : M} (h : unitOrbit (R:=R) x y) :
    unitOrbit (R:=R) y x := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, ?_⟩
  rw [← hu, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem unitOrbit_trans {x y z : M} (h₁ : unitOrbit (R:=R) x y)
    (h₂ : unitOrbit (R:=R) y z) : unitOrbit (R:=R) x z := by
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  exact ⟨v*u, by rw [Units.val_mul, mul_smul, hu, hv]⟩

theorem unitOrbit_of_collision {x y : M} {u v : Rˣ}
    (h : (u:R) • x = (v:R) • y) : unitOrbit (R:=R) x y := by
  use v⁻¹*u
  rw [Units.val_mul, mul_smul, h, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

theorem unitOrbit_zero_left {y : M} (h : unitOrbit (R:=R) 0 y) : y=0 := by
  obtain ⟨u,hu⟩ := h
  simpa using hu.symm

end Orbits

#print axioms unitOrbit_of_collision
#print axioms unitOrbit_zero_left
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

section Annihilator
variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M]

/-- The annihilator seen from the coefficient polynomial ring, before
localization. Its principality can thus use the ordinary polynomial PID. -/
noncomputable def baseAnnihilator (x : M) : Ideal R :=
  letI : Module R M := Module.compHom M (algebraMap R S)
  LinearMap.ker (LinearMap.toSpanSingleton R M x)

theorem mem_baseAnnihilator (x : M) (g : R) :
    g ∈ (baseAnnihilator (R:=R) (S:=S) x) ↔ (algebraMap R S g) • x = 0 := by
  rfl

/-- An annihilator relation in an Away localization vanishes under any
evaluation killing the generator of the polynomial annihilator ideal.
This is the forward direction needed even when f is reducible. -/
theorem eval_zero_of_base_generator {p f : R} [IsLocalization.Away p S]
    (x : M) (hf : baseAnnihilator (R:=R) (S:=S) x = Ideal.span {f})
    {B : Type*} [CommRing B] [IsDomain B] (e : S →+* B)
    (he : e (algebraMap R S f) = 0) {s : S} (hs : s • x = 0) :
    e s = 0 := by
  obtain ⟨k,g,hg⟩ := IsLocalization.Away.surj p s
  have hkill : (algebraMap R S g) • x=0 := by
    rw [← hg, mul_comm s, mul_smul, hs, smul_zero]
  have hm := (mem_baseAnnihilator (R:=R) (S:=S) x g).2 hkill
  rw [hf, Ideal.mem_span_singleton] at hm
  obtain ⟨q,rfl⟩ := hm
  have hev := congrArg e hg
  simp only [map_mul, map_pow, he, zero_mul] at hev
  exact (mul_eq_zero.mp hev).resolve_right
    ((IsUnit.map e (IsLocalization.Away.algebraMap_isUnit p)).pow k).ne_zero

end Annihilator

#print axioms mem_baseAnnihilator
#print axioms eval_zero_of_base_generator
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

section Evaluation
variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module S M]
variable {B : Type*} [CommRing B] [IsDomain B]

/-- An actual equality between two multiples of the base label can only
occur inside an equality class of the evaluated scalars. -/
theorem eval_eq_of_smul_eq {p f : R} [IsLocalization.Away p S]
    (x : M) (hf : baseAnnihilator (R:=R) (S:=S) x = Ideal.span {f})
    (e : S →+* B) (he : e (algebraMap R S f)=0)
    {s t : S} (hst : s • x = t • x) : e s=e t := by
  have hz : (s-t) • x=0 := by rw [sub_smul,hst,sub_self]
  exact sub_eq_zero.mp (by
    simpa only [map_sub] using eval_zero_of_base_generator (p := p) x hf e he hz)

end Evaluation

#print axioms eval_eq_of_smul_eq
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- For unit-related labels, two actual bad orientations force the sum
of the weights into the polynomial annihilator. The difference hypothesis
is available for distinct rational offsets. -/
theorem weight_sum_mem_of_double_collision
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M]
    (base x y : M) (u v : R) (w : Sˣ)
    (hx : x = (w:S) • base)
    (hunit : IsUnit (algebraMap R S (u-v)))
    (hxy : (algebraMap R S u) • x = (algebraMap R S v) • y)
    (hyx : (algebraMap R S u) • y = (algebraMap R S v) • x) :
    u+v ∈ baseAnnihilator (R:=R) (S:=S) base := by
  have hI : Function.Injective (fun z : M => (algebraMap R S u - algebraMap R S v) • z) :=
    fun _ _ h => hunit.smul_left_cancel.mp (by simpa only [map_sub] using h)
  have hk := (both_orientations hI hxy hyx).2
  apply (mem_baseAnnihilator (R:=R) (S:=S) base (u+v)).2
  apply w.isUnit.smul_left_cancel.mp
  rw [smul_zero, smul_smul, mul_comm (w:S), ← smul_smul, ← hx, map_add]
  exact hk

#print axioms weight_sum_mem_of_double_collision
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule

/-- A nonzero generator of the base annihilator cannot contain any
nonunit polynomial factor inverted by the localization. -/
theorem inverted_nonunit_factor_not_dvd
    {R S M : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] (x : M) {f u : R}
    (hf : baseAnnihilator (R:=R) (S:=S) x = Ideal.span {f})
    (hf0 : f ≠ 0) (hu : ¬ IsUnit u) (hunit : IsUnit (algebraMap R S u)) :
    ¬ u ∣ f := by
  intro h
  obtain ⟨q,hfq⟩ := h
  have hfm : f ∈ baseAnnihilator (R:=R) (S:=S) x := by
    rw [hf]
    exact Ideal.subset_span (Set.mem_singleton f)
  have hfx := (mem_baseAnnihilator (R:=R) (S:=S) x f).mp hfm
  have hqx : (algebraMap R S q) • x=0 := by
    apply hunit.smul_left_cancel.mp
    rw [smul_zero,smul_smul,← map_mul,← hfq,hfx]
  have hq := (mem_baseAnnihilator (R:=R) (S:=S) x q).mpr hqx
  rw [hf,Ideal.mem_span_singleton] at hq
  obtain ⟨v,hv⟩ := hq
  have hh : f*1 = f*(u*v) := by
    calc
      f*1 = f := mul_one f
      _ = u*q := hfq
      _ = f*(u*v) := by rw [hv]; ac_rfl
  exact hu (IsUnit.of_mul_eq_one v (mul_left_cancel₀ hf0 hh).symm)

#print axioms inverted_nonunit_factor_not_dvd
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule

/-- For a chosen pair of distinct offsets, failure is confined to the
one possible sum picked out by the base annihilator. -/
theorem a_good_orientation_of_weight_sum
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M]
    (base x y : M) (u v : R) (w : Sˣ)
    (hx : x = (w:S) • base)
    (hunit : IsUnit (algebraMap R S (u-v)))
    (hs : u+v ∉ baseAnnihilator (R:=R) (S:=S) base) :
    (algebraMap R S u) • x ≠ (algebraMap R S v) • y ∨
    (algebraMap R S u) • y ≠ (algebraMap R S v) • x := by
  classical
  by_cases hxy : (algebraMap R S u) • x = (algebraMap R S v) • y
  · exact Or.inr (fun hyx => hs (weight_sum_mem_of_double_collision base x y u v w hx hunit hxy hyx))
  · exact Or.inl hxy

#print axioms a_good_orientation_of_weight_sum
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

section ComplexRoot
variable {I M : Type*} [Fintype I] [AddCommGroup M]

/-- A nonconstant annihilator has a complex root at which every
weight is nonzero, even when the annihilator is reducible. -/
theorem exists_good_complex_root (a : I → ℚ) [Module (BlockRing a) M]
    (x : M) (f : ℚ[X]) (hdegree : 0 < f.degree)
    (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) x = Ideal.span {f}) :
    ∃ z : ℂ, f.eval₂ (Rat.castHom ℂ) z = 0 ∧
      ∀ i : I, z + (a i : ℂ) ≠ 0 := by
  let φ : ℚ →+* ℂ := Rat.castHom ℂ
  have hf0 : f ≠ 0 := by intro h; subst f; simp at hdegree
  obtain ⟨z,hz⟩ := Complex.exists_root (f := f.map φ) (by
    rwa [Polynomial.degree_map_eq_of_injective φ.injective])
  have hz' : f.eval₂ φ z = 0 := by simpa only [Polynomial.IsRoot, Polynomial.eval_map] using hz
  refine ⟨z,hz',fun i hi => ?_⟩
  have hz₁ : z = φ (-a i) := by
    rw [map_neg]
    change z = -(a i : ℂ)
    exact eq_neg_of_add_eq_zero_left hi
  have hr : f.IsRoot (-a i) := by
    rw [hz₁, Polynomial.eval₂_at_apply] at hz'
    exact φ.injective (by simpa only [map_zero] using hz')
  have hd : X + C (a i) ∣ f := by
    have h := Polynomial.dvd_iff_isRoot.mpr hr
    simpa only [map_neg, sub_neg_eq_add] using h
  have hnonunit : ¬ IsUnit (X + C (a i) : ℚ[X]) := by
    intro h
    have hdeg := Polynomial.degree_eq_zero_of_isUnit h
    rw [Polynomial.degree_X_add_C] at hdeg
    exact (by decide : (1 : WithBot ℕ) ≠ 0) hdeg
  exact inverted_nonunit_factor_not_dvd x hf hf0 hnonunit (weight_isUnit a i) hd

#print axioms exists_good_complex_root
end ComplexRoot
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

section ReverseEval
variable {R S M B : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] [CommRing B] [IsDomain B]

/-- If polynomial evaluation detects divisibility by the chosen generator,
its Away extension detects the corresponding annihilator relation exactly. -/
theorem smul_zero_of_eval_zero {p f : R} [IsLocalization.Away p S] (x : M)
    (hf : baseAnnihilator (R:=R) (S:=S) x = Ideal.span {f})
    (e : S →+* B) (he : ∀ g : R, e (algebraMap R S g)=0 → f ∣ g)
    {s : S} (hs : e s=0) : s • x=0 := by
  obtain ⟨k,g,hg⟩ := IsLocalization.Away.surj p s
  have hg' : e (algebraMap R S g)=0 := by rw [← hg,map_mul,hs,zero_mul]
  have hm : g ∈ baseAnnihilator (R:=R) (S:=S) x := by
    rw [hf,Ideal.mem_span_singleton]
    exact he g hg'
  have hz := (mem_baseAnnihilator (R:=R) (S:=S) x g).mp hm
  have hunit := (IsLocalization.Away.algebraMap_isUnit (S:=S) p).pow k
  apply hunit.smul_left_cancel.mp
  rw [smul_zero,smul_smul,mul_comm ((algebraMap R S p)^k),hg]
  exact hz

/-- The reverse condition holds for a rational degree-one annihilator
written in monic form, because the factor theorem applies. -/
theorem rational_linear_generator_detects
    {S M : Type*} [CommRing S] [Algebra ℚ[X] S]
    [AddCommGroup M] [Module S M] {p : ℚ[X]} [IsLocalization.Away p S]
    (x : M) (z : ℚ)
    (hf : baseAnnihilator (R:=ℚ[X]) (S:=S) x = Ideal.span {X-C z})
    (e : S →+* ℚ) (he : ∀ g : ℚ[X], e (algebraMap ℚ[X] S g)=g.eval z)
    {s : S} : e s = 0 ↔ s • x = 0 := by
  constructor
  · apply smul_zero_of_eval_zero (p:=p) x hf e
    intro g hg
    apply Polynomial.dvd_iff_isRoot.mpr
    change g.eval z = 0
    simpa only [he] using hg
  · apply eval_zero_of_base_generator (p:=p) x hf e
    simp [he]

end ReverseEval

#print axioms smul_zero_of_eval_zero
#print axioms rational_linear_generator_detects
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

def integerOffsets (m : ℕ) (i : Fin m) : ℤ := (i.val : ℤ)+1

/-- Explicit modular evaluation of the integer block ring at the
shift r. The unit hypotheses are for every individual weight, not
only for the chosen reduction prime. -/
noncomputable def shiftedEvaluation (m d r : ℕ)
    (hu : ∀ i : Fin m, IsUnit (r+(i.val:ZMod d)+1)) :
    BlockRing (integerOffsets m) →+* ZMod d :=
  liftBlock (integerOffsets m)
    (Polynomial.eval₂RingHom (Int.castRingHom (ZMod d)) (r : ZMod d)) (by
      intro i
      simpa [integerOffsets, add_assoc] using hu i)

theorem shiftedEvaluation_weight (m d r : ℕ)
    (hu : ∀ i : Fin m, IsUnit (r+(i.val:ZMod d)+1)) (i : Fin m) :
    shiftedEvaluation m d r hu
        (algebraMap ℤ[X] (BlockRing (integerOffsets m)) (X + C (integerOffsets m i))) =
      r+(i.val:ZMod d)+1 := by
  unfold shiftedEvaluation
  rw [liftBlock_apply]
  simp [integerOffsets,add_assoc]

#print axioms shiftedEvaluation_weight
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- Assemble independent permutation choices in equal-key blocks.
An output collision cannot cross different keys, so the local injections
suffice. This is independent of the sort construction. -/
theorem assemble_key_matching {I K T : Type*} (key : I → K)
    (out : I → I → T)
    (hsep : ∀ i j i' j', key j = key i → key j' = key i' →
        out i j = out i' j' → key i = key i')
    (hlocal : ∀ k : K, ∃ e : Equiv.Perm {i // key i=k},
      Function.Injective (fun i : {i // key i=k} => out i.val (e i).val)) :
    ∃ σ : Equiv.Perm I, Function.Injective (fun i => out i (σ i)) := by
  classical
  choose e he using hlocal
  let σ : Equiv.Perm I := Equiv.ofFiberEquiv e
  have hσ (i : I) : key (σ i) = key i := Equiv.ofFiberEquiv_map e i
  have hx (i : I) : σ i = (e (key i) ⟨i,rfl⟩).val := rfl
  refine ⟨σ, ?_⟩
  intro i j h
  have hkey := hsep i (σ i) j (σ j) (hσ i) (hσ j) h
  change out i (σ i) = out j (σ j) at h
  rw [hx i,hx j] at h
  let j' : {q // key q = key i} := ⟨j,hkey.symm⟩
  have heval : ∀ k (hj : key j=k), (e (key j) ⟨j,rfl⟩).val = (e k ⟨j,hj⟩).val := by
    intro k hj
    subst k
    rfl
  rw [heval (key i) hkey.symm] at h
  exact congrArg Subtype.val (he (key i) (a₁:=⟨i,rfl⟩) (a₂:=j') h)

#print axioms assemble_key_matching
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule

/-- Solve a particular two-label block whenever at least one orientation
does not collide. The uniqueness hypothesis identifies the whole fibre. -/
theorem matching_on_pair {I T : Type*} (u v : I) (huv : u ≠ v)
    (hall : ∀ i : I, i = u ∨ i = v) (out : I → I → T)
    (h : out u u ≠ out v v ∨ out u v ≠ out v u) :
    ∃ σ : Equiv.Perm I, Function.Injective (fun i => out i (σ i)) := by
  classical
  rcases h with h | h
  · refine ⟨Equiv.refl I, ?_⟩
    intro i j he
    rcases hall i with rfl|rfl <;> rcases hall j with rfl|rfl
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl
  · refine ⟨Equiv.swap u v, ?_⟩
    intro i j he
    change out i (Equiv.swap u v i) = out j (Equiv.swap u v j) at he
    rcases hall i with rfl|rfl <;> rcases hall j with rfl|rfl
    · rfl
    · exact (h (by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using he)).elim
    · exact (h (by simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using he.symm)).elim
    · rfl

#print axioms matching_on_pair
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- Matching sorted data in equal-product-magnitude blocks. A weight
magnitude appears at most twice, so each block has at most two labels. -/
theorem matching_of_aligned_keys {n : ℕ} {T : Type*}
    (A B : Fin n → ℝ) (hA : Monotone A) (hB : Monotone B)
    (hAp : ∀ i, 0 < A i) (hBp : ∀ i, 0 < B i)
    (hthree : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      A i = A j → A i = A k → False)
    (out : Fin n → Fin n → T)
    (hmag : ∀ i j i' j', out i j = out i' j' →
      A i * B j = A i' * B j')
    (hflip : ∀ i j, i ≠ j → A i * B i = A j * B j →
      out i i ≠ out j j ∨ out i j ≠ out j i) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => out i (σ i)) := by
  classical
  let key := fun i => A i * B i
  have ordered {i j : Fin n} (hij : i ≤ j) (h : key i = key j) :
      A i = A j ∧ B i = B j := by
    have h₁ := mul_le_mul_of_nonneg_left (hB hij) (hAp i).le
    have h₂ := mul_le_mul_of_nonneg_right (hA hij) (hBp j).le
    change A i*B i=A j*B j at h
    constructor
    · by_contra hne
      have hh := mul_lt_mul_of_pos_right (lt_of_le_of_ne (hA hij) hne) (hBp j)
      linarith
    · by_contra hne
      have hh := mul_lt_mul_of_pos_left (lt_of_le_of_ne (hB hij) hne) (hAp i)
      linarith
  have factors {i j : Fin n} (h : key i = key j) : A i = A j ∧ B i = B j := by
    rcases le_total i j with hle|hle
    · exact ordered hle h
    · have hh := ordered hle h.symm
      exact ⟨hh.1.symm,hh.2.symm⟩
  apply assemble_key_matching key out
  · intro i j i' j' hj hj' h
    have hval := hmag i j i' j' h
    change A i*B i = A i'*B i'
    rwa [(factors hj).2,(factors hj').2] at hval
  · intro k
    by_cases htwo : ∃ i j : {i // key i=k}, i ≠ j
    · obtain ⟨i,j,hij⟩ := htwo
      have hall (t : {i // key i=k}) : t=i ∨ t=j := by
        by_contra hn
        obtain ⟨hti,htj⟩ := not_or.mp hn
        exact hthree i.val j.val t.val (fun h => hij (Subtype.ext h))
          (fun h => hti (Subtype.ext h.symm)) (fun h => htj (Subtype.ext h.symm))
          (factors (i.property.trans j.property.symm)).1
          (factors (i.property.trans t.property.symm)).1
      exact matching_on_pair i j hij hall (fun x y => out x.val y.val)
        (hflip i.val j.val (fun h => hij (Subtype.ext h))
          (i.property.trans j.property.symm))
    · refine ⟨Equiv.refl _, ?_⟩
      intro i j _
      by_contra h
      exact htwo ⟨i,j,h⟩

#print axioms matching_of_aligned_keys
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

section NonlinearWeights
variable {I M : Type*} [Fintype I] [AddCommGroup M]

/-- Distinct rational offsets have a unit weight difference. If the base
annihilator has degree at least two, the two orientations cannot both
collide on two members of its unit orbit. -/
theorem nonlinear_good_orientation (a : I → ℚ) [Module (BlockRing a) M]
    (base x y : M) (w : (BlockRing a)ˣ) (hx : x=(w:BlockRing a) • base)
    {f : ℚ[X]} (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base = Ideal.span {f})
    (hdeg : 2 ≤ f.degree) {i j : I} (hij : a i ≠ a j) :
    (algebraMap ℚ[X] (BlockRing a) (X+C (a i))) • x ≠
      (algebraMap ℚ[X] (BlockRing a) (X+C (a j))) • y ∨
    (algebraMap ℚ[X] (BlockRing a) (X+C (a i))) • y ≠
      (algebraMap ℚ[X] (BlockRing a) (X+C (a j))) • x := by
  let u : ℚ[X] := X+C (a i)
  let v : ℚ[X] := X+C (a j)
  have hdiff : u-v=C (a i-a j) := by
    dsimp [u,v]
    rw [map_sub]
    ring
  have hunit : IsUnit (algebraMap ℚ[X] (BlockRing a) (u-v)) := by
    rw [hdiff]
    exact IsUnit.map (algebraMap ℚ[X] (BlockRing a))
      (IsUnit.map (C : ℚ →+* ℚ[X]) (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)))
  have hsum : u+v=C (2:ℚ)*X+C (a i+a j) := by
    dsimp [u,v]
    rw [map_add, show (2:ℚ) = 1+1 by norm_num, map_add, map_one]
    ring
  have hsumdeg : (u+v).degree = 1 := by rw [hsum,Polynomial.degree_linear (by norm_num : (2:ℚ) ≠ 0)]
  have hsum0 : u+v ≠ 0 := by
    intro hz
    rw [hz,Polynomial.degree_zero] at hsumdeg
    exact (by decide : (⊥ : WithBot ℕ) ≠ 1) hsumdeg
  have hsum_nmem : u+v ∉ baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base := by
    rw [hf,Ideal.mem_span_singleton]
    intro h
    have hle := Polynomial.degree_le_of_dvd h hsum0
    rw [hsumdeg] at hle
    exact (by decide : ¬ ((2 : WithBot ℕ) ≤ 1)) (hdeg.trans hle)
  exact a_good_orientation_of_weight_sum base x y u v w hx hunit hsum_nmem

#print axioms nonlinear_good_orientation
end NonlinearWeights
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- Once the two families in a nonlinear orbit are ordered by their
evaluated squared moduli, this is the complete complex-root assignment
on that orbit. Ordering is imposed here as an explicit interface. -/
theorem nonlinear_orbit_aligned {n : ℕ} {I M : Type*} [Fintype I] [AddCommGroup M]
    (a : I → ℚ) [Module (BlockRing a) M] (idx : Fin n → I)
    (ha : Function.Injective (fun i => a (idx i))) (base : M) (labels : Fin n → (BlockRing a)ˣ)
    {f : ℚ[X]} (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base = Ideal.span {f})
    (hdeg : 2 ≤ f.degree) (z : ℂ) (hz : f.eval₂ (Rat.castHom ℂ) z = 0)
    (hz' : ∀ i : Fin n, z+(a (idx i) : ℂ)≠0)
    (e : BlockRing a →+* ℂ)
    (he : ∀ g : ℚ[X], e (algebraMap ℚ[X] (BlockRing a) g) = g.eval₂ (Rat.castHom ℂ) z)
    (hA : Monotone (fun i => Complex.normSq (z+(a (idx i) : ℂ))))
    (hB : Monotone (fun i => Complex.normSq (e (labels i : BlockRing a)))) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective
      (fun i => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) •
        ((labels (σ i) : BlockRing a) • base)) := by
  let A : Fin n → ℝ := fun i => Complex.normSq (z+(a (idx i) : ℂ))
  let B : Fin n → ℝ := fun i => Complex.normSq (e (labels i : BlockRing a))
  let U : Fin n → BlockRing a := fun i => algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))
  let out : Fin n → Fin n → M := fun i j => U i • ((labels j : BlockRing a) • base)
  have hw (i : Fin n) : e (U i) = z+(a (idx i) : ℂ) := by simp [U,he]
  have hmod : ∀ i j i' j', out i j = out i' j' → A i*B j=A i'*B j' := by
    intro i j i' j' h
    have h' : (U i*(labels j : BlockRing a)) • base =
        (U i'*(labels j' : BlockRing a)) • base := by simpa only [out,mul_smul] using h
    have heq := eval_eq_of_smul_eq (p:=blockPolynomial a) base hf e
      (by rwa [he]) h'
    simpa only [map_mul,hw,Complex.normSq_mul,A,B] using congrArg Complex.normSq heq
  have hthree : ∀ i j k, i≠j → i≠k → j≠k → A i=A j → A i=A k → False := by
    intro i j k hij hik hjk h₁ h₂
    have ne (s t : Fin n) (h : s≠t) : (a (idx s) : ℝ) ≠ (a (idx t) : ℝ) :=
      fun h' => h (ha (by exact_mod_cast h'))
    apply no_three_offset_norms z (a (idx i) : ℝ) (a (idx j) : ℝ) (a (idx k) : ℝ)
      (ne i j hij) (ne i k hik) (ne j k hjk)
    · simpa [A] using h₁
    · simpa [A] using h₂
  refine matching_of_aligned_keys A B hA hB
    (fun i => Complex.normSq_pos.mpr (hz' i))
    (fun i => Complex.normSq_pos.mpr ((IsUnit.map e (labels i).isUnit).ne_zero))
    hthree out hmod ?_
  intro i j hij _
  exact nonlinear_good_orientation a base ((labels i : BlockRing a) • base)
    ((labels j : BlockRing a) • base) (labels i) rfl hf hdeg (i:=idx i) (j:=idx j)
    (fun h => hij (ha h))

#print axioms nonlinear_orbit_aligned
end SunDistinctPowers.CharZeroModule


namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- Remove the sortedness interface of the nonlinear branch by labeling
the two sorted lists with independent permutations. -/
theorem nonlinear_orbit_matching {n : ℕ} {I M : Type*} [Fintype I] [AddCommGroup M]
    (a : I → ℚ) [Module (BlockRing a) M] (idx : Fin n → I)
    (ha : Function.Injective (fun i => a (idx i)))
    (base : M) (labels : Fin n → (BlockRing a)ˣ)
    {f : ℚ[X]} (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base = Ideal.span {f})
    (hdeg : 2 ≤ f.degree)
    (sorter : ∀ q : Fin n → ℝ, ∃ π : Equiv.Perm (Fin n), Monotone (fun i => q (π i))) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective
      (fun i => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) •
        ((labels (σ i) : BlockRing a) • base)) := by
  have hd : 0 < f.degree := (by decide : (0 : WithBot ℕ) < 2).trans_le hdeg
  obtain ⟨z,hz,hzu⟩ := exists_good_complex_root a base f hd hf
  let e : BlockRing a →+* ℂ := liftBlock a
    (Polynomial.eval₂RingHom (Rat.castHom ℂ) z) (fun i => isUnit_iff_ne_zero.mpr (by
      simpa using hzu i))
  have he (g : ℚ[X]) : e (algebraMap ℚ[X] (BlockRing a) g) = g.eval₂ (Rat.castHom ℂ) z :=
    liftBlock_apply a (Polynomial.eval₂RingHom (Rat.castHom ℂ) z) _ g
  obtain ⟨α,hα⟩ := sorter (fun i => Complex.normSq (z+(a (idx i):ℂ)))
  obtain ⟨β,hβ⟩ := sorter (fun i => Complex.normSq (e (labels i:BlockRing a)))
  obtain ⟨π,hπ⟩ := nonlinear_orbit_aligned a (fun i => idx (α i))
    (ha.comp α.injective) base (fun i => labels (β i)) hf hdeg z hz
      (fun i => hzu (idx (α i))) e he hα hβ
  refine ⟨α.symm.trans (π.trans β),?_⟩
  intro i j h
  apply α.symm.injective
  apply hπ
  simpa using h

#print axioms nonlinear_orbit_matching
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- Every degree-one rational polynomial ideal has a generator X-C z.
The constant leading coefficient is a unit in the base ring. -/
theorem linear_generator_monic (f : ℚ[X]) (h : f.degree=1) :
    ∃ z : ℚ, Ideal.span {f} = Ideal.span {X-C z} := by
  have hn : f.natDegree=1 := natDegree_eq_of_degree_eq_some h
  obtain ⟨a,ha,b,hab⟩ := Polynomial.natDegree_eq_one.mp hn
  refine ⟨-b/a,?_⟩
  have hscalar : a*(-b/a)= -b := by field_simp
  have he : C a * (X - C ((-b) / a)) = f := by
    rw [← hab,mul_sub,← map_mul,hscalar,map_neg,sub_neg_eq_add]
  rw [← he, ← Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_eq_top.mpr (IsUnit.map (C : ℚ →+* ℚ[X]) (isUnit_iff_ne_zero.mpr ha)),
    Ideal.top_mul]

/-- A nonzero base point cannot have a unit in its polynomial annihilator. -/
theorem base_generator_not_unit
    {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module S M] (x : M) {f : R} (hx : x ≠ 0)
    (hf : baseAnnihilator (R:=R) (S:=S) x = Ideal.span {f}) : ¬ IsUnit f := by
  intro hu
  apply hx
  have hh : (1 : R) ∈ baseAnnihilator (R:=R) (S:=S) x := by
    rw [hf,Ideal.span_singleton_eq_top.mpr hu]
    exact Submodule.mem_top
  simpa using (mem_baseAnnihilator (R:=R) (S:=S) x 1).mp hh

#print axioms linear_generator_monic
#print axioms base_generator_not_unit
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial
open scoped BigOperators

/-- Zero polynomial annihilator: evaluate at a real argument beyond
all negative offsets, so weight magnitudes are distinct. -/
theorem zero_annihilator_orbit_matching {n : ℕ} {I M : Type*}
    [Fintype I] [AddCommGroup M] (a : I → ℚ) [Module (BlockRing a) M]
    (idx : Fin n → I) (ha : Function.Injective (fun i => a (idx i)))
    (base : M) (labels : Fin n → (BlockRing a)ˣ)
    (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base = Ideal.span {(0 : ℚ[X])})
    (noTie : ∀ (w x : Fin n → ℝ), Function.Injective (fun i => |w i|) →
      (∀ i, x i≠0) → ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => w i*x (σ i))) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective
      (fun i => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) •
        ((labels (σ i) : BlockRing a) • base)) := by
  classical
  let t : ℝ := 1 + ∑ i, |(a i : ℝ)|
  have hpos (i : I) : 0 < t+(a i : ℝ) := by
    have hle : |(a i : ℝ)| ≤ ∑ j, |(a j : ℝ)| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (a j : ℝ)) (Finset.mem_univ i)
    have hh := neg_abs_le (a i : ℝ)
    linarith [show t=1+∑ j, |(a j : ℝ)| from rfl]
  let e : BlockRing a →+* ℝ := liftBlock a
    (Polynomial.eval₂RingHom (Rat.castHom ℝ) t)
    (fun i => isUnit_iff_ne_zero.mpr (by simpa using (hpos i).ne'))
  have he (g : ℚ[X]) : e (algebraMap ℚ[X] (BlockRing a) g) = g.eval₂ (Rat.castHom ℝ) t :=
    liftBlock_apply a (Polynomial.eval₂RingHom (Rat.castHom ℝ) t) _ g
  let A : Fin n → ℝ := fun i => t+(a (idx i) : ℝ)
  let B : Fin n → ℝ := fun i => e (labels i : BlockRing a)
  have hA : Function.Injective (fun i => |A i|) := by
    intro i j h
    change |t + (a (idx i) : ℝ)| = |t + (a (idx j) : ℝ)| at h
    rw [abs_of_pos (hpos (idx i)),abs_of_pos (hpos (idx j))] at h
    apply ha
    have hc := add_left_cancel h
    exact_mod_cast hc
  have hB (i : Fin n) : B i ≠ 0 := (IsUnit.map e (labels i).isUnit).ne_zero
  obtain ⟨π,hπ⟩ := noTie A B hA hB
  refine ⟨π, ?_⟩
  intro i j h
  let w (k : Fin n) := algebraMap ℚ[X] (BlockRing a) (X+C (a (idx k)))
  have hw (k : Fin n) : e (w k)=A k := by simp [w,he,A]
  have hs : (w i*(labels (π i):BlockRing a)) • base =
      (w j*(labels (π j):BlockRing a)) • base := by simpa only [w,mul_smul] using h
  have hh := eval_eq_of_smul_eq (p:=blockPolynomial a) base hf e
    (by rw [map_zero,map_zero]) hs
  apply hπ
  simpa only [map_mul,hw,B] using hh

#print axioms zero_annihilator_orbit_matching
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- With three distinct free offsets, a prescribed forbidden sum cannot
block both pairs sharing the first offset. -/
theorem three_distinct_offsets_allow_pair (a b c s : ℚ) (hbc : b ≠ c) :
    a+b ≠ s ∨ a+c ≠ s := by
  by_cases h : a+b=s
  · exact Or.inr (fun h' => hbc (add_left_cancel (h.trans h'.symm)))
  · exact Or.inl h

#print axioms three_distinct_offsets_allow_pair
end SunDistinctPowers.CharZeroModule


