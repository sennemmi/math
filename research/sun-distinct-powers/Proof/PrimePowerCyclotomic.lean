import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace SunPower
open MvPolynomial
variable {I R : Type*} [CommRing R] [DecidableEq I]

noncomputable def replaceAt (j : I) (a : MvPolynomial I R) : MvPolynomial I R →ₐ[R] MvPolynomial I R :=
  bind₁ (fun k => if k = j then a else X k)

@[simp] theorem replaceAt_X (j k : I) (a : MvPolynomial I R) :
    replaceAt j a (X k) = if k = j then a else X k := by
  simp [replaceAt]

theorem line_dvd_sub_replace (j : I) (a f : MvPolynomial I R) :
    X j - a ∣ f - replaceAt j a f := by
  induction f using MvPolynomial.induction_on with
  | C b =>
    simp [replaceAt]
  | add f g hf hg =>
    rw [map_add]
    convert dvd_add hf hg using 1; ring
  | mul_X f k hf =>
    have hX : X j - a ∣ X k - replaceAt j a (X k) := by
      by_cases h : k = j
      · subst k
        simp
      · simp [h]
    rw [map_mul]
    convert dvd_add (dvd_mul_of_dvd_left hf (X k))
      (dvd_mul_of_dvd_right hX (replaceAt j a f)) using 1; ring

theorem distinctX {i j : I} [Nontrivial R] (hij : i ≠ j) :
    (X i : MvPolynomial I R) ≠ X j := by
  intro h
  have g := congrArg (MvPolynomial.eval (fun k : I => if k=i then (1:R) else 0)) h
  have hji : j ≠ i := hij.symm
  simp [hji] at g

theorem line_dvd_iff_replace_zero {i j : I} (hij : i ≠ j) (f : MvPolynomial I R) :
    X j - X i ∣ f ↔ replaceAt j (X i) f = 0 := by
  constructor
  · rintro ⟨b, rfl⟩
    simp [hij]
  · intro h
    simpa [h] using line_dvd_sub_replace j (X i) f

theorem line_prime [IsDomain R] {i j : I} (hij : i ≠ j) :
    Prime (X j - (X i : MvPolynomial I R)) := by
  refine ⟨sub_ne_zero.mpr (distinctX hij.symm), ?_, ?_⟩
  · intro hu
    have hz := hu.map (replaceAt j (X i : MvPolynomial I R)).toRingHom
    simp [hij] at hz
  · intro f g h
    rw [line_dvd_iff_replace_zero hij, map_mul, mul_eq_zero] at h
    exact h.imp (line_dvd_iff_replace_zero hij f).mpr (line_dvd_iff_replace_zero hij g).mpr

theorem line_not_dvd_ordered [IsDomain R] [LinearOrder I] {i j k l : I}
    (hij : i < j) (hkl : k < l) (hne : (i,j) ≠ (k,l)) :
    ¬ (X j - (X i : MvPolynomial I R)) ∣ (X l - X k) := by
  rw [line_dvd_iff_replace_zero hij.ne, map_sub, replaceAt_X, replaceAt_X]
  intro h
  have hh := sub_eq_zero.mp h
  by_cases hl : l=j <;> by_cases hk : k=j
  · exact hkl.ne (hk.trans hl.symm)
  · have hik : i=k := by
      by_contra h'
      apply distinctX (R:=R) h'
      simpa [hl,hk] using hh
    exact hne (Prod.ext hik hl.symm)
  · have hli : l=i := by
      by_contra h'
      apply distinctX (R:=R) h'
      simpa [hl,hk] using hh
    have hji : j < i := by simpa [hk,hli] using hkl
    exact (not_lt_of_ge hij.le) hji
  · apply distinctX (R:=R) hkl.ne.symm
    simpa [hl,hk] using hh

theorem prod_dvd_of_pairwise_prime {E A : Type*} [CommMonoidWithZero A]
    (s : Finset E) (f : E → A) (a : A)
    (hp : ∀ i ∈ s, Prime (f i))
    (hn : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ f i ∣ f j)
    (hd : ∀ i ∈ s, f i ∣ a) : s.prod f ∣ a := by
  classical
  induction s using Finset.induction_on generalizing a with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨b,hb⟩ := hd i (Finset.mem_insert_self i s)
    have H : s.prod f ∣ b := by
      apply ih b
      · intro j hj
        exact hp j (Finset.mem_insert_of_mem hj)
      · intro j hj k hk h
        exact hn j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) h
      · intro j hj
        have hj' : j ∈ insert i s := Finset.mem_insert_of_mem hj
        have h := hd j hj'
        rw [hb] at h
        exact ((hp j hj').dvd_mul.mp h).resolve_left
          (hn j hj' i (Finset.mem_insert_self i s) (fun he => hi (he ▸ hj)))
    rw [Finset.prod_insert hi, hb]
    exact mul_dvd_mul_left _ H

end SunPower


namespace SunPower
open MvPolynomial Equiv
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℤ

variable {n : ℕ}

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem inPairs (p : Fin n × Fin n) : p ∈ pairs n ↔ p.1 < p.2 := by
  simp [pairs]

def vand {A : Type*} [CommRing A] (v : Fin n → A) :=
  (pairs n).prod (fun p => v p.2 - v p.1)

theorem map_vand {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (v : Fin n → A) : ψ (vand v) = vand (fun i => ψ (v i)) := by
  simp [vand, map_prod]

def wAlt {A : Type*} [CommRing A] (v : Fin n → A → A) (u : Fin n → A) :
    A :=
  ∑ σ : Equiv.Perm (Fin n),
    ((Equiv.Perm.sign σ : ℤ) : A) * vand (fun i => v i (u (σ i)))

theorem map_wAlt {A B : Type*} [CommRing A] [CommRing B] (ψ : A →+* B)
    (u : Fin n → A) (v : Fin n → A → A) (v' : Fin n → B → B)
    (h : ∀ i a, ψ (v i a) = v' i (ψ a)) :
    ψ (wAlt v u) = wAlt v' (fun i => ψ (u i)) := by
  simp only [wAlt, map_sum, map_mul, map_intCast, map_vand, h]

theorem wAlt_swap_zero (u : Fin n → P n) (v : Fin n → P n → P n)
    (i j : Fin n) (hij : i ≠ j) (hu : u i = u j) :
    wAlt v u = 0 := by
  classical
  let s : Equiv.Perm (Fin n) := Equiv.swap i j
  have hs (a : Fin n) : u (s a) = u a := by
    by_cases ha : a=i
    · subst a
      simpa [s] using hu.symm
    by_cases hb : a=j
    · subst a
      simpa [s] using hu
    simp [s, Equiv.swap_apply_of_ne_of_ne ha hb]
  let f : Equiv.Perm (Fin n) → P n := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : P n) * vand (fun l => v l (u (σ l)))
  have hv (σ : Equiv.Perm (Fin n)) : f (s*σ) = - f σ := by
    have hsign : Equiv.Perm.sign s = -1 := by simpa [s] using Equiv.Perm.sign_swap hij
    simp [f, Equiv.Perm.mul_apply, hs, hsign]
  change ∑ σ, f σ = 0
  have hsum : (∑ σ, f (s * σ)) = ∑ σ, f σ := Equiv.sum_comp (Equiv.mulLeft s) f
  simp only [hv, Finset.sum_neg_distrib] at hsum
  have htwo : (2 : P n) * (∑ σ, f σ) = 0 := by linear_combination -hsum
  exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)

def weightPower {A : Type*} [CommRing A] (w : ℕ) (z : A) : A := (1+z)^w-1

noncomputable def altPower (w : Fin n → ℕ) (t : ℕ) : P n :=
  wAlt (fun i z => weightPower (w i) z ^ t) X

theorem altPower_factor (w : Fin n → ℕ) (t : ℕ) :
    ∃ q : P n, altPower w t = vand X * q := by
  change vand X ∣ altPower w t
  unfold vand
  apply prod_dvd_of_pairwise_prime
  · intro p hp
    exact line_prime ((inPairs p).mp hp).ne
  · intro p hp q hq hne
    exact line_not_dvd_ordered ((inPairs p).mp hp) ((inPairs q).mp hq) hne
  · intro p hp
    have hij := ((inPairs p).mp hp).ne
    rw [line_dvd_iff_replace_zero hij]
    let ψ : P n →+* P n := (replaceAt p.2 (X p.1 : P n)).toRingHom
    change ψ (wAlt (fun i z => weightPower (w i) z ^ t) X) = 0
    rw [map_wAlt ψ X _ (fun i z => weightPower (w i) z ^ t) (fun i a => by
      simp [weightPower])]
    refine wAlt_swap_zero _ _ p.1 p.2 hij ?_
    simp [ψ, hij]

section Weighted
variable {A : Type*} [CommRing A]

def powerMatrix (x : Fin n → A) (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) A :=
  fun i j => x i ^ e j

def powerPermanent (w : Fin n → A) (e : Fin n → ℕ) : A :=
  ∑ τ : Equiv.Perm (Fin n), ∏ j, w (τ j) ^ e j

theorem weighted_det_sum (w u : Fin n → A) (e : Fin n → ℕ) :
    (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : A) *
      (powerMatrix (fun i => w i * u (σ i)) e).det) =
      powerPermanent w e * (powerMatrix u e).det := by
  classical
  simp only [Matrix.det_apply', powerMatrix, mul_pow, Finset.prod_mul_distrib,
    Finset.mul_sum, powerPermanent]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  let g : Equiv.Perm (Fin n) → A := fun σ =>
    ((Equiv.Perm.sign σ : ℤ) : A) * ∏ j, u (σ j) ^ e j
  have hx : (∑ σ, g (σ * τ)) = ∑ σ, g σ := Equiv.sum_comp (Equiv.mulRight τ) g
  have hy : (∑ σ : Equiv.Perm (Fin n), (∏ j, w (τ j) ^ e j) * g (σ * τ)) =
      ∑ σ : Equiv.Perm (Fin n), (∏ j, w (τ j) ^ e j) * g σ := by
    simpa only [← Finset.mul_sum] using congrArg (fun z => (∏ j, w (τ j) ^ e j) * z) hx
  change _ = ∑ σ : Equiv.Perm (Fin n), (∏ j, w (τ j) ^ e j) * g σ
  rw [← hy]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp only [g, map_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.mul_apply]
  ring

theorem vand_as_matrix (v : Fin n → A) :
    vand v = (powerMatrix v (fun i => i.val)).det := by
  change vand v = (Matrix.vandermonde v).det
  rw [Matrix.det_vandermonde]
  unfold vand pairs
  rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  simp only [Finset.prod_ite, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  ext j
  simp

theorem weighted_leading_vand (w u : Fin n → A) :
    wAlt (fun i a => w i * a) u =
      powerPermanent w (fun i => i.val) * vand u := by
  simp only [wAlt, vand_as_matrix]
  exact weighted_det_sum w u _

end Weighted

section ConstantTerm
open Polynomial

noncomputable def scalePoly (n : ℕ) : P n →+* Polynomial (P n) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i => Polynomial.X * Polynomial.C (MvPolynomial.X i))

@[simp] theorem scalePoly_X (i : Fin n) :
    scalePoly n (MvPolynomial.X i) =
      Polynomial.X * Polynomial.C (MvPolynomial.X i) := by
  simp [scalePoly]

noncomputable def geomDiv {A : Type*} [CommRing A] (z : Polynomial A) : ℕ → Polynomial A
  | 0 => 0
  | k + 1 => (1+Polynomial.X*z)*(geomDiv z k) + z

theorem geomDiv_mul {A : Type*} [CommRing A] (z : Polynomial A) (k : ℕ) :
    Polynomial.X * geomDiv z k = (1 + Polynomial.X * z)^k - 1 := by
  induction k with
  | zero => simp [geomDiv]
  | succ k ih =>
    calc
      _ = (1+Polynomial.X*z)*(Polynomial.X*geomDiv z k) + Polynomial.X*z := by
        simp only [geomDiv]
        ring
      _ = _ := by rw [ih, pow_succ]; ring

@[simp] theorem geomDiv_eval0 {A : Type*} [CommRing A] (z : Polynomial A) (k : ℕ) :
    (Polynomial.evalRingHom (0:A)) (geomDiv z k) =
      (k:A) * (Polynomial.evalRingHom (0:A)) z := by
  induction k with
  | zero => simp [geomDiv]
  | succ k ih =>
    change Polynomial.eval 0 (geomDiv z k) = (k:A) * Polynomial.eval 0 z at ih
    simp [geomDiv, ih, Nat.cast_succ, add_mul]

theorem vand_scale {A : Type*} [CommRing A] (c : A) (u : Fin n → A) :
    vand (fun i => c * u i) = c^(pairs n).card * vand u := by
  simp only [vand, ← mul_sub, Finset.prod_mul_distrib, Finset.prod_const]

theorem wAlt_scale {A : Type*} [CommRing A] (c : A) (u : Fin n → A)
    (v : Fin n → A → A) :
    wAlt (fun i a => c * v i a) u = c^(pairs n).card * wAlt v u := by
  simp only [wAlt, vand_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem scale_vand :
    scalePoly n (vand MvPolynomial.X) =
      (Polynomial.X : Polynomial (P n))^(pairs n).card *
        vand (fun (i : Fin n) => Polynomial.C (MvPolynomial.X i : P n)) := by
  simp only [map_vand, scalePoly_X]
  rw [vand_scale]

theorem scale_alt (w : Fin n → ℕ) :
    scalePoly n (altPower w 1) =
      Polynomial.X^(pairs n).card *
        wAlt (fun i z => geomDiv z (w i)) (fun i => Polynomial.C (MvPolynomial.X i)) := by
  unfold altPower
  simp only [pow_one]
  rw [map_wAlt (scalePoly n) MvPolynomial.X _ (fun i z => weightPower (w i) z)
    (fun i a => by simp [weightPower])]
  simp only [scalePoly_X]
  calc
    _ = wAlt (fun i z => Polynomial.X * geomDiv z (w i))
          (fun i => Polynomial.C (MvPolynomial.X i)) := by
      unfold wAlt
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      apply congrArg (fun z => ((Equiv.Perm.sign σ : ℤ) : Polynomial (P n)) * z)
      apply congrArg vand
      funext i
      exact (geomDiv_mul _ _).symm
    _ = _ := wAlt_scale _ _ _

theorem scale_eval0 (q : P n) :
    (Polynomial.evalRingHom (0:P n)) (scalePoly n q) =
      MvPolynomial.C (MvPolynomial.constantCoeff q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [scalePoly]
  | add p q hp hq => simp only [map_add, hp,hq]
  | mul_X p i hp =>
    have hzero : Polynomial.evalRingHom (0:P n) (scalePoly n (MvPolynomial.X i)) = 0 := by simp
    simp only [map_mul, hzero, MvPolynomial.constantCoeff_X, map_zero, mul_zero]

theorem vand_X_nonzero : (vand (MvPolynomial.X : Fin n → P n)) ≠ 0 := by
  unfold vand
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => sub_ne_zero.mpr
    (distinctX ((inPairs p).mp hp).ne.symm))

set_option maxHeartbeats 400000 in
theorem altPower_factor_const (w : Fin n → ℕ) :
    ∃ q : P n, altPower w 1 = vand MvPolynomial.X * q ∧
      MvPolynomial.constantCoeff q =
        powerPermanent (fun i => (w i : ℤ)) (fun i => i.val) := by
  obtain ⟨q,hq⟩ := altPower_factor w 1
  refine ⟨q,hq,?_⟩
  have h := congrArg (scalePoly n) hq
  rw [scale_alt, map_mul, scale_vand, mul_assoc] at h
  have hx : (Polynomial.X^(pairs n).card : Polynomial (P n)) ≠ 0 :=
    pow_ne_zero _ Polynomial.X_ne_zero
  let E := Polynomial.evalRingHom (0:P n)
  let y : Fin n → Polynomial (P n) := fun i => Polynomial.C (MvPolynomial.X i)
  have hy (i : Fin n) : E (y i) = MvPolynomial.X i := by simp [E,y]
  have hEa : E (wAlt (fun i z => geomDiv z (w i)) y) =
      wAlt (fun i z => (w i : P n) * z) MvPolynomial.X := by
    rw [map_wAlt E y _ (fun i z => (w i : P n) * z)
      (fun i a => geomDiv_eval0 a (w i))]
    simp only [hy]
  have hEv : E (vand y) = vand MvPolynomial.X := by simp only [map_vand,hy]
  have h0 : E (scalePoly n q) = MvPolynomial.C (MvPolynomial.constantCoeff q) := scale_eval0 q
  have he := congrArg E (mul_left_cancel₀ hx h)
  change E (wAlt (fun i z => geomDiv z (w i)) y) = E (vand y * scalePoly n q) at he
  rw [hEa,map_mul,hEv,h0,weighted_leading_vand, mul_comm (powerPermanent _ _) _] at he
  have hmain := mul_left_cancel₀ vand_X_nonzero he
  have hcast : (MvPolynomial.C (powerPermanent (fun i => (w i : ℤ)) (fun i => i.val)) : P n) =
      powerPermanent (fun i => (w i : P n)) (fun i => i.val) := by
    simp only [powerPermanent, map_sum, map_prod, map_pow, map_natCast]
  rw [← hcast] at hmain
  exact (MvPolynomial.C_injective (Fin n) ℤ hmain).symm

end ConstantTerm

section Residue

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]

omit [IsDomain R] in
theorem eval_zero_residue (ψ : R →+* S) (u : Fin n → R)
    (hu : ∀ i, ψ (u i) = 0) (q : P n) :
    ψ (MvPolynomial.eval₂Hom (Int.castRingHom R) u q) =
      (Int.castRingHom S) (MvPolynomial.constantCoeff q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq,hr]
  | mul_X q i hq => simp [hu]

theorem vand_nonzero_iff_inj (v : Fin n → R) :
    vand v ≠ 0 ↔ Function.Injective v := by
  rw [vand_as_matrix]
  exact Matrix.det_vandermonde_ne_zero_iff

theorem weights_over_one_residue (w x : Fin n → ℕ) (z : R) (ψ : R →+* S)
    (hz : ψ z = 1) (hx : Function.Injective (fun i => z^(x i)))
    (hn : (Int.castRingHom S) (powerPermanent (fun i => (w i : ℤ)) (fun i => i.val)) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => z^(x (σ i) * w i)) := by
  classical
  let u : Fin n → R := fun i => z^(x i)-1
  let ev := MvPolynomial.eval₂Hom (Int.castRingHom R) u
  have h0 : ∀ i, ψ (u i) = 0 := fun i => by simp [u,hz]
  obtain ⟨q,hq,hC⟩ := altPower_factor_const w
  have hqN : ev q ≠ 0 := by
    intro hy
    have hr := eval_zero_residue ψ u h0 q
    change ψ (ev q) = _ at hr
    rw [hy, map_zero, hC] at hr
    exact hn hr.symm
  have hu : Function.Injective u := by
    intro i j h
    apply hx
    have hh := congrArg (fun a : R => a+1) h
    simpa [u] using hh
  have hV : vand u ≠ 0 := (vand_nonzero_iff_inj u).mpr hu
  have hprod := congrArg ev hq
  have hnon : ev (altPower w 1) ≠ 0 := by
    rw [hprod, map_mul, map_vand]
    simpa [ev] using mul_ne_zero hV hqN
  have hsum : wAlt (fun i v => weightPower (w i) v) u ≠ 0 := by
    unfold altPower at hnon
    simp only [pow_one] at hnon
    rw [map_wAlt ev _ _ (fun i z => weightPower (w i) z)
      (fun i a => by simp [weightPower])] at hnon
    simpa [ev] using hnon
  by_contra hbad
  apply hsum
  unfold wAlt
  refine Finset.sum_eq_zero (fun σ _ => ?_)
  have hV0 : vand (fun i => weightPower (w i) (u (σ i))) = 0 := by
    by_contra hnV
    have hInj := (vand_nonzero_iff_inj _).mp hnV
    apply (not_exists.mp hbad) σ
    intro i j heq
    apply hInj
    simp [u, weightPower, ← pow_mul, heq]
  simp [hV0]

end Residue

section Cyclotomic

open Polynomial

theorem prime_power_weights {p k : ℕ} [Fact p.Prime] (w : Fin n → ℕ)
    (x : Fin n → ZMod (p^(k+1))) (hx : Function.Injective x)
    (hc : (Int.castRingHom (ZMod p))
      (powerPermanent (fun i => (w i : ℤ)) (fun i => i.val)) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n),
      Function.Injective (fun i => (w i : ZMod (p^(k+1))) * x (σ i)) := by
  classical
  have hp : p.Prime := Fact.out
  let d := p^(k+1)
  have hd : 0 < d := pow_pos hp.pos _
  letI : NeZero d := ⟨hd.ne'⟩
  let f := Polynomial.cyclotomic d ℤ
  let A := AdjoinRoot f
  let z : A := AdjoinRoot.root f
  letI : IsDomain A := AdjoinRoot.isDomain_of_prime
    ((Polynomial.cyclotomic.irreducible hd).prime)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hcprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hcroot : f.eval₂ (Int.castRingHom ℂ) ζ = 0 := by
    change (Polynomial.cyclotomic d ℤ).eval₂ _ _ = 0
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int]
    exact hcprim.isRoot_cyclotomic hd
  let ψC : A →+* ℂ := AdjoinRoot.lift (f:=f) (Int.castRingHom ℂ) ζ hcroot
  letI : NeZero (d : A) := ⟨fun he => by
    have he' := congrArg ψC he
    have hc0 : (d:ℂ) = 0 := by simpa using he'
    exact (Nat.cast_ne_zero.mpr hd.ne') hc0⟩
  have hprim : IsPrimitiveRoot z d := by
    apply Polynomial.isRoot_cyclotomic_iff.mp
    have hh := AdjoinRoot.isRoot_root f
    have hcA : AdjoinRoot.of f = Int.castRingHom A := Subsingleton.elim _ _
    rwa [hcA, Polynomial.map_cyclotomic_int] at hh
  have hproot : f.eval₂ (Int.castRingHom (ZMod p)) 1 = 0 := by
    change (Polynomial.cyclotomic (p^(k+1)) ℤ).eval₂ _ _ = 0
    rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic_int,
      Polynomial.eval_one_cyclotomic_prime_pow]
    exact ZMod.natCast_self p
  let ψ : A →+* ZMod p := AdjoinRoot.lift (f:=f) (Int.castRingHom (ZMod p)) 1 hproot
  have hz : ψ z = 1 := AdjoinRoot.lift_root hproot
  have hinj : Function.Injective (fun i => z^(x i).val) := by
    intro i j h
    apply hx
    have hh := hprim.pow_inj (ZMod.val_lt (x i)) (ZMod.val_lt (x j)) h
    simpa using congrArg (fun v : ℕ => (v : ZMod d)) hh
  obtain ⟨σ,hσ⟩ := weights_over_one_residue w (fun i => (x i).val) z ψ hz hinj hc
  refine ⟨σ,?_⟩
  intro i j he
  apply hσ
  refine pow_eq_pow_of_modEq ?_ hprim.pow_eq_one
  exact (ZMod.natCast_eq_natCast_iff _ _ d).mp (by simpa [Nat.cast_mul, mul_comm] using he)

end Cyclotomic

end SunPower

#print axioms SunPower.altPower_factor_const
#print axioms SunPower.weights_over_one_residue
#print axioms SunPower.prime_power_weights
