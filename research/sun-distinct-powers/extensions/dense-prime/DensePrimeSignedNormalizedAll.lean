import DensePrimeSignedGainArithmetic
import DensePrimeSignedGainSeparation
import DensePrimeSignedCycle

/-! A genuine rainbow theorem for already normalized signed unit rows.
Exact walk arithmetic controls equality inside each component; positive
real rescaling separates the different components. -/
open scoped BigOperators
namespace DensePrime.SignedNormalizedAll

open DensePrime.GainPaths DensePrime.SignedGainArithmetic

variable {k d M : Nat}

private def components (a : Fin k → ℤ) (x : Fin k → (ZMod d)ˣ) : Setoid (Fin k) where
  r u v := Nonempty (Walk (Adj a x) u v)
  iseqv :=
    ⟨fun u => ⟨.nil u⟩,
      fun ⟨p⟩ => ⟨Walk.reverse adj_symm p⟩,
      fun ⟨p⟩ ⟨q⟩ => ⟨Walk.append p q⟩⟩

private theorem denominator_ne {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hn : ∀ i, a i≠0) {u v : Fin k} (p : Walk (Adj a x) u v) : denominator p≠0 := by
  induction p with
  | nil => simp [denominator]
  | snoc p e ih => exact mul_ne_zero ih (hn _)

private theorem denominator_unit {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (ha : ∀ i, IsUnit (a i:ZMod d)) {u v : Fin k} (p : Walk (Adj a x) u v) :
    IsUnit (denominator p:ZMod d) := by
  induction p with
  | nil => simp [denominator]
  | snoc p e ih =>
    rw [denominator,Int.cast_mul]
    exact ih.mul (ha (second e))

private theorem connected_inj {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hi : Function.Injective x) (hu : ∀ i, IsUnit (a i:ZMod d)) (hn : ∀ i, a i≠0)
    (P : Fin k → ℚˣ) (hP : ∀ {u v} (e : Adj a x u v), P v=P u*edgeGain hn e)
    {u v : Fin k} (p : Walk (Adj a x) u v) (H : P u=P v) : u=v := by
  have K := potential_along (edgeGain hn) P hP p
  rw [←H] at K
  have hg : gain (edgeGain hn) p=1 :=
    mul_left_cancel (show P u*gain (edgeGain hn) p=P u*1 by simpa using K.symm)
  have h := congrArg (fun unit : ℚˣ => (unit:ℚ)) hg
  rw [walk_gain_ratio hn p,Units.val_one] at h
  have hne : (denominator p:ℚ)≠0 := by exact_mod_cast denominator_ne hn p
  have he : numerator p=denominator p := by
    have h' := (div_eq_iff hne).mp h
    rw [one_mul] at h'
    exact_mod_cast h'
  have hmod := walk_congruence p
  rw [he] at hmod
  apply hi
  exact Units.ext ((denominator_unit hu p).mul_left_cancel hmod)

/-- Unit integer rows of signed size at most M, unit column labels,
and modulus exceeding twice the longest cycle's product scale. -/
theorem normalized_rainbow {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hk : 3≤k) (hM : 1≤M) (hd : 2*M^k<d)
    (ha : ∀ i, |a i|≤(M:ℤ)) (hu : ∀ i, IsUnit (a i:ZMod d)) (hn : ∀ i, a i≠0)
    (ai : Function.Injective a) (xi : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin k),
      Function.Injective (fun i => (a i:ZMod d)*(x (σ i):ZMod d)) := by
  classical
  have hk₂ : 2≤k := by omega
  obtain ⟨P,hP⟩ := exists_signed_potentials hk₂ hM hd ha hn
  let C := components a x
  let q : Fin k → Quotient C := Quotient.mk C
  have qs : Function.Surjective q := by
    intro v
    refine Quotient.inductionOn v ?_
    intro i
    exact ⟨i,rfl⟩
  letI : Finite (Quotient C) := Finite.of_surjective q qs
  letI : Fintype (Quotient C) := Fintype.ofFinite _
  let eC := Fintype.equivFin (Quotient C)
  let c (i : Fin k) := eC (q i)
  let R (i : Fin k) : ℝ := ((P i:ℚˣ):ℚ)
  have hR (i : Fin k) : R i≠0 := by
    change ((↑(P i):ℚ):ℝ)≠0
    exact_mod_cast (Units.ne_zero (P i))
  have Ri (i j : Fin k) (hc : c i=c j) (hr : R i=R j) : i=j := by
    have cq : q i=q j := eC.injective hc
    obtain ⟨p⟩ : Nonempty (Walk (Adj a x) i j) := Quotient.exact cq
    have hr' : (P i:ℚ)=(P j:ℚ) := by
      change ((↑(P i):ℚ):ℝ)=((↑(P j):ℚ):ℝ) at hr
      exact_mod_cast hr
    exact connected_inj xi hu hn P hP p (Units.ext hr')
  obtain ⟨Q,hQi,hQ₀,hQ⟩ := DensePrime.SignedGainSeparation.separate_components c R hR Ri
  have fi : Function.Injective (fun i => (a i:ℝ)) := by
    intro i j h
    apply ai
    change (a i:ℝ)=(a j:ℝ) at h
    exact_mod_cast h
  have f₀ (i : Fin k) : (a i:ℝ)≠0 := by exact_mod_cast hn i
  apply DensePrime.SignedCycle.matching_of_signed_potentials hk (fun i => (a i:ℝ)) Q
    fi hQi f₀ hQ₀ (fun i j => (a i:ZMod d)*(x j:ZMod d))
  intro i j u v E
  let b : Adj a x u v := ⟨i,j,E⟩
  have hc : c u=c v := congrArg eC (Quotient.sound ⟨Walk.snoc (.nil u) b⟩)
  have Eq := congrArg (fun y : ℚˣ => (y:ℚ)) (hP b)
  change (P v:ℚ)=(P u:ℚ)*((a (first b):ℚ)/(a (second b):ℚ)) at Eq
  rw [witness_ratio hk₂ hM hd ha hn (chosen_collision b) E] at Eq
  have H_j : (a j:ℚ)≠0 := by exact_mod_cast hn j
  have Hq : (P v:ℚ)*(a j:ℚ)=(P u:ℚ)*(a i:ℚ) := by
    rw [Eq,mul_assoc,div_mul_cancel₀ _ H_j]
  have Hr : R v*(a j:ℝ)=R u*(a i:ℝ) := by
    change ((↑(P v):ℚ):ℝ)*(a j:ℝ)=((↑(P u):ℚ):ℝ)*(a i:ℝ)
    exact_mod_cast Hq
  have Rq := hQ u v hc
  symm
  apply mul_right_cancel₀ (hR u)
  calc
    (a j:ℝ)*Q v*R u = (Q v*R u)*(a j:ℝ) := by ring
    _ = (R v*(a j:ℝ))*Q u := by rw [Rq]; ring
    _ = (a i:ℝ)*Q u*R u := by rw [Hr]; ring

#print axioms connected_inj
#print axioms normalized_rainbow

end DensePrime.SignedNormalizedAll
