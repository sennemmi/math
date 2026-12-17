import RealMatching
import Mathlib.Algebra.Polynomial.FieldDivision
import CharZeroModule
import RealMatchingComplete

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- The degree-one orbit, normalized to its monic linear generator.
All labels are distinct elements of the same unit orbit. -/
theorem linear_orbit_matching {n : ℕ} {I M : Type*} [Fintype I] [AddCommGroup M]
    (hm : 3 ≤ n) (a : I → ℚ) [Module (BlockRing a) M] (idx : Fin n → I)
    (ha : Function.Injective (fun i => a (idx i))) (base : M) (labels : Fin n → (BlockRing a)ˣ)
    (hlabels : Function.Injective (fun i => (labels i : BlockRing a) • base))
    (z : ℚ)
    (hf : baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base = Ideal.span {X-C z})
    (hz : ∀ i : I, z+a i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective
      (fun i => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) •
        ((labels (σ i) : BlockRing a) • base)) := by
  let e : BlockRing a →+* ℚ := liftBlock a (Polynomial.evalRingHom z)
    (fun i => isUnit_iff_ne_zero.mpr (by simpa using hz i))
  have he (g : ℚ[X]) : e (algebraMap ℚ[X] (BlockRing a) g) = g.eval z := by
    exact liftBlock_apply a (Polynomial.evalRingHom z) _ g
  have detect {s : BlockRing a} : e s=0 ↔ s • base=0 :=
    rational_linear_generator_detects (p:=blockPolynomial a) base z hf e he
  let W : Fin n → ℝ := fun i => ((z+a (idx i) : ℚ):ℝ)
  let X : Fin n → ℝ := fun i => (e (labels i : BlockRing a) : ℝ)
  have hw : Function.Injective W := by
    intro i j h
    apply ha
    have h' : z+a (idx i)=z+a (idx j) := by
      change ((z+a (idx i) : ℚ) : ℝ) = ((z+a (idx j) : ℚ) : ℝ) at h
      exact_mod_cast h
    exact add_left_cancel h'
  have hx : Function.Injective X := by
    intro i j h
    have h' : e (labels i : BlockRing a) = e (labels j : BlockRing a) := by
      change (e (labels i : BlockRing a):ℝ) = (e (labels j : BlockRing a):ℝ) at h
      exact_mod_cast h
    have hz' : e ((labels i : BlockRing a)-(labels j : BlockRing a))=0 := by
      rw [map_sub,h',sub_self]
    apply hlabels
    simpa only [sub_smul,sub_eq_zero] using detect.mp hz'
  have hw0 (i : Fin n) : W i ≠ 0 := by
    intro h
    apply hz (idx i)
    change ((z+a (idx i) : ℚ) : ℝ) = 0 at h
    exact_mod_cast h
  have hx0 (i : Fin n) : X i ≠ 0 := by
    intro h
    apply (IsUnit.map e (labels i).isUnit).ne_zero
    change (e (labels i : BlockRing a):ℝ) = 0 at h
    exact_mod_cast h
  obtain ⟨σ,hσ⟩ := RealMatchingComplete.signed_real_matching hm W X hw hx hw0 hx0
  refine ⟨σ,?_⟩
  intro i j h
  apply hσ
  let U : Fin n → BlockRing a := fun k => algebraMap ℚ[X] (BlockRing a) (Polynomial.X+C (a (idx k)))
  have h' : (U i*(labels (σ i) : BlockRing a)) • base =
      (U j*(labels (σ j) : BlockRing a)) • base := by simpa only [U,mul_smul] using h
  have hz' : e (U i*(labels (σ i) : BlockRing a)-U j*(labels (σ j) : BlockRing a)) = 0 := by
    apply detect.mpr
    rw [sub_smul,h',sub_self]
  have hw' (k : Fin n) : e (U k)=z+a (idx k) := by simp [U,he]
  rw [map_sub,map_mul,map_mul,hw',hw',sub_eq_zero] at hz'
  change ((z+a (idx i) : ℚ) : ℝ) * (e (labels (σ i) : BlockRing a) : ℝ) =
    ((z+a (idx j) : ℚ) : ℝ) * (e (labels (σ j) : BlockRing a) : ℝ)
  exact_mod_cast hz'

#print axioms linear_orbit_matching
end SunDistinctPowers.CharZeroModule



namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- All three annihilator types for a single component of size at least
three, with any chosen distinct offsets in the ambient block ring. -/
theorem large_unit_orbit_matching {n : ℕ} {I M : Type*} [Fintype I] [AddCommGroup M]
    (hm : 3 ≤ n) (a : I → ℚ) [Module (BlockRing a) M] (idx : Fin n → I)
    (ha : Function.Injective (fun i => a (idx i)))
    (base : M) (hbase : base≠0) (labels : Fin n → (BlockRing a)ˣ)
    (hlabels : Function.Injective (fun i => (labels i : BlockRing a) • base))
    (sorter : ∀ q : Fin n → ℝ, ∃ π : Equiv.Perm (Fin n), Monotone (fun i => q (π i)))
    (noTie : ∀ (w x : Fin n → ℝ), Function.Injective (fun i => |w i|) →
      (∀ i, x i≠0) → ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => w i*x (σ i))) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective
      (fun i => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) •
        ((labels (σ i) : BlockRing a) • base)) := by
  classical
  let L := baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base
  let f := Submodule.IsPrincipal.generator L
  have hf : L=Ideal.span {f} := (Ideal.span_singleton_generator L).symm
  by_cases hf0 : f=0
  · have h0 : L=Ideal.span {(0:ℚ[X])} := by rw [← hf0,hf]
    exact zero_annihilator_orbit_matching a idx ha base labels h0 noTie
  · have hn0 : f.natDegree ≠ 0 := by
      intro h
      apply base_generator_not_unit base hbase hf
      apply Polynomial.isUnit_iff_degree_eq_zero.mpr
      rw [Polynomial.degree_eq_natDegree hf0,h,Nat.cast_zero]
    by_cases hn1 : f.natDegree = 1
    · obtain ⟨z,hz⟩ := linear_generator_monic f (by
        rw [Polynomial.degree_eq_natDegree hf0,hn1,Nat.cast_one])
      have hspan := hf.trans hz
      have hzu (j : I) : z+a j≠0 := by
        intro he
        have hj : a j = -z := eq_neg_of_add_eq_zero_right he
        have hN : ¬ IsUnit (X+C (a j):ℚ[X]) := Polynomial.not_isUnit_X_add_C _
        have hD : (X+C (a j):ℚ[X]) ∣ X-C z := by rw [hj,map_neg,sub_eq_add_neg]
        exact inverted_nonunit_factor_not_dvd base hspan (Polynomial.X_sub_C_ne_zero z)
          hN (weight_isUnit a j) hD
      exact linear_orbit_matching hm a idx ha base labels hlabels z hspan hzu
    · apply nonlinear_orbit_matching a idx ha base labels hf _ sorter
      have hdeg : 2 ≤ f.natDegree := by omega
      rw [Polynomial.degree_eq_natDegree hf0]
      exact_mod_cast hdeg

#print axioms large_unit_orbit_matching
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- The forbidden sum for a size-two orbit depends only on its base
annihilator, not on the particular weights tentatively assigned to it. -/
theorem unit_orbit_forbidden_sum {I M : Type*} [Fintype I] [AddCommGroup M]
    (a : I → ℚ) [Module (BlockRing a) M] (base : M) (hbase : base≠0) :
    ∃ s : ℚ, ∀ i j : I, a i ≠ a j → a i+a j≠s →
      ∀ x y : (BlockRing a)ˣ,
      let u := algebraMap ℚ[X] (BlockRing a) (X+C (a i))
      let v := algebraMap ℚ[X] (BlockRing a) (X+C (a j))
      u • ((x:BlockRing a) • base) ≠ v • ((y:BlockRing a) • base) ∨
      u • ((y:BlockRing a) • base) ≠ v • ((x:BlockRing a) • base) := by
  classical
  let L := baseAnnihilator (R:=ℚ[X]) (S:=BlockRing a) base
  let f := Submodule.IsPrincipal.generator L
  have hf : L=Ideal.span {f} := (Ideal.span_singleton_generator L).symm
  by_cases hl : f.degree=1
  · obtain ⟨z,hz⟩ := linear_generator_monic f hl
    refine ⟨-2*z,?_⟩
    intro i j hij hsum x y
    let u : ℚ[X] := X + C (a i)
    let v : ℚ[X] := X + C (a j)
    have hdiff : u-v=C (a i-a j) := by dsimp [u,v]; rw [map_sub]; ring
    have hunit : IsUnit (algebraMap ℚ[X] (BlockRing a) (u-v)) := by
      rw [hdiff]
      exact IsUnit.map _ (IsUnit.map (C : ℚ→+*ℚ[X])
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)))
    apply a_good_orientation_of_weight_sum base _ _ u v x rfl hunit
    change u+v ∉ L
    rw [hf,hz,Ideal.mem_span_singleton,Polynomial.dvd_iff_isRoot]
    intro h
    change (u+v).eval z=0 at h
    simp [u,v] at h
    exact hsum (by linarith)
  · refine ⟨0,?_⟩
    intro i j hij _
    intro x y
    by_cases h0 : f=0
    · let u : ℚ[X] := X+C (a i)
      let v : ℚ[X] := X+C (a j)
      have hdiff : u-v=C (a i-a j) := by dsimp [u,v]; rw [map_sub]; ring
      have hunit : IsUnit (algebraMap ℚ[X] (BlockRing a) (u-v)) := by
        rw [hdiff]
        exact IsUnit.map _ (IsUnit.map (C : ℚ→+*ℚ[X])
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hij)))
      apply a_good_orientation_of_weight_sum base _ _ u v x rfl hunit
      change u+v ∉ L
      rw [hf,h0,Ideal.mem_span_singleton,zero_dvd_iff]
      intro h
      have h' := congrArg (fun P : ℚ[X] => P.coeff 1) h
      norm_num [u,v] at h'
    · have hn0 : f.natDegree≠0 := by
        intro hh
        exact base_generator_not_unit base hbase hf
          (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree h0,hh,Nat.cast_zero]))
      have hn1 : f.natDegree≠1 := by
        intro hh
        exact hl (by rw [Polynomial.degree_eq_natDegree h0,hh,Nat.cast_one])
      have hd : 2 ≤ f.degree := by
        have hh : 2 ≤ f.natDegree := by omega
        rw [Polynomial.degree_eq_natDegree h0]
        exact_mod_cast hh
      exact nonlinear_good_orientation a base ((x:BlockRing a) • base)
        ((y:BlockRing a) • base) x rfl hf hd hij

#print axioms unit_orbit_forbidden_sum
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- Glue matchings between two partitioned index sets. This version lets
the allocated weights and the original labels have different partitions. -/
theorem assemble_allocated_orbits {I J K T : Type*}
    (wkey : I → K) (xkey : J → K) (out : I → J → T)
    (hsep : ∀ i j i' j', out i j = out i' j' → xkey j = xkey j')
    (hlocal : ∀ k : K, ∃ e : {i // wkey i=k} ≃ {j // xkey j=k},
      Function.Injective (fun i : {i // wkey i=k} => out i.val (e i).val)) :
    ∃ σ : I ≃ J, Function.Injective (fun i => out i (σ i)) := by
  classical
  choose e he using hlocal
  let σ : I ≃ J := Equiv.ofFiberEquiv e
  have hσ (i : I) : xkey (σ i) = wkey i := Equiv.ofFiberEquiv_map e i
  have hx (i : I) : σ i = (e (wkey i) ⟨i,rfl⟩).val := rfl
  refine ⟨σ,?_⟩
  intro i j h
  have hkey : wkey i = wkey j := (hσ i).symm.trans ((hsep _ _ _ _ h).trans (hσ j))
  change out i (σ i) = out j (σ j) at h
  rw [hx i,hx j] at h
  let j' : {q // wkey q = wkey i} := ⟨j,hkey.symm⟩
  have heval : ∀ k (hj : wkey j=k), (e (wkey j) ⟨j,rfl⟩).val = (e k ⟨j,hj⟩).val := by
    intro k hj
    subst k
    rfl
  rw [heval (wkey i) hkey.symm] at h
  exact congrArg Subtype.val (he (wkey i) (a₁:=⟨i,rfl⟩) (a₂:=j') h)

#print axioms assemble_allocated_orbits
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule
open Polynomial

/-- Complete local solver for any size of unit orbit, using at most
one forbidden sum for an orbit of size two. -/
theorem unit_orbit_matching_avoiding {I M : Type*} [Fintype I] [AddCommGroup M]
    (a : I → ℚ) [Module (BlockRing a) M] (base : M) (hbase : base≠0) :
    ∃ forbidden : ℚ, ∀ (n : ℕ) (idx : Fin n → I) (ha : Function.Injective (fun i => a (idx i)))
      (labels : Fin n → (BlockRing a)ˣ)
      (hlabels : Function.Injective (fun i => (labels i : BlockRing a) • base)),
      (∀ i j : Fin n, n=2 → i≠j → a (idx i)+a (idx j)≠forbidden) →
      ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i =>
        (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx i)))) • ((labels (σ i):BlockRing a) • base)) := by
  classical
  obtain ⟨forbidden,hf⟩ := unit_orbit_forbidden_sum a base hbase
  refine ⟨forbidden,?_⟩
  intro n idx ha labels hlabels hsum
  by_cases hn : 3≤n
  · exact large_unit_orbit_matching hn a idx ha base hbase labels hlabels
      RealMatching.monotone_permutation RealMatching.matching_of_distinct_weight_magnitudes
  · by_cases hn₂ : n=2
    · let i : Fin n := ⟨0,by omega⟩
      let j : Fin n := ⟨1,by omega⟩
      have hij : i≠j := by
        intro h
        have hv := congrArg Fin.val h
        change 0=1 at hv
        omega
      have hc (l : Fin n) : l=i ∨ l=j := by
        have hv := l.isLt
        by_cases h0 : l.val=0
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext (by change l.val=1; omega))
      exact matching_on_pair i j hij hc
        (fun t u => (algebraMap ℚ[X] (BlockRing a) (X+C (a (idx t)))) •
          ((labels u:BlockRing a) • base))
        (hf (idx i) (idx j) (fun h => hij (ha h)) (hsum i j hn₂ hij) (labels i) (labels j))
    · refine ⟨Equiv.refl _,?_⟩
      intro i j _
      apply Fin.ext
      have hi := i.isLt
      have hj := j.isLt
      omega

#print axioms unit_orbit_matching_avoiding
end SunDistinctPowers.CharZeroModule

