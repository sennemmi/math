import HallPaigeExclusion

namespace SunDistinctPowers.CyclicBlockTransfer
open HallPaigeExclusion

/-- A large projected transversal gives an ordered matching for arbitrarily
enumerated units. The cast to residues preserves injectivity. -/
theorem large_matching (hMP : MuyesserPokrovskiyThm14.{0})
    {d r m : ℕ} (hd : 1<d) (hm : 3≤m) (hlarge : mpThreshold hMP≤m)
    (h : r+m<d.minFac-1) (u : Fin m → (ZMod d)ˣ) (hu : Function.Injective u) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => (r+(i.val:ZMod d)+1) * ((u (σ i) : (ZMod d)ˣ) : ZMod d)) := by
  classical
  have hlt : r+m < d.minFac := by omega
  let hc : ∀ i : Fin m, Nat.Coprime (r+i.val+1) d := coprime_coefficients_of_minFac hlt
  let rows := coefficientSet hc
  let column (i : Fin m) : UnitRows d := Additive.ofMul (u i)
  let cols := Finset.univ.image column
  have hcolI : Function.Injective column := fun _ _ h => hu (congrArg Additive.toMul h)
  have hcard : cols.card=m := by rw [Finset.card_image_of_injective _ hcolI,Finset.card_univ,Fintype.card_fin]
  obtain ⟨e,he⟩ := least_factor_transversal hMP hd hm hlarge h cols hcard
  let R (i : Fin m) : ↥rows := ⟨coefficient hc i,Finset.mem_image_of_mem _ (by simp)⟩
  let C (i : Fin m) : ↥cols := ⟨column i,Finset.mem_image_of_mem _ (by simp)⟩
  have hi (i : Fin m) : r+i.val+1 < d := by
    have hmin := Nat.minFac_le (by omega : 0<d)
    omega
  have hR : Function.Bijective R := by
    constructor
    · intro i j hij
      have h₁ := congrArg (fun x : ↥rows => ((x.val.toMul : (ZMod d)ˣ) : ZMod d).val) hij
      change ((ZMod.unitOfCoprime _ (hc i) : (ZMod d)ˣ):ZMod d).val =
        ((ZMod.unitOfCoprime _ (hc j) : (ZMod d)ˣ):ZMod d).val at h₁
      rw [ZMod.coe_unitOfCoprime,ZMod.coe_unitOfCoprime,
        ZMod.val_natCast_of_lt (hi i), ZMod.val_natCast_of_lt (hi j)] at h₁
      apply Fin.ext
      omega
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  have hC : Function.Bijective C := by
    constructor
    · intro i j he
      exact hcolI (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let σ : Equiv.Perm (Fin m) := (Equiv.ofBijective R hR).trans (e.trans (Equiv.ofBijective C hC).symm)
  have hσ (i : Fin m) : C (σ i) = e (R i) := (Equiv.ofBijective C hC).apply_symm_apply _
  refine ⟨σ,?_⟩
  intro i j hxy
  apply hR.1
  apply he
  change (R i).val + (e (R i)).val = (R j).val + (e (R j)).val
  rw [← hσ i,← hσ j]
  have hval (k : Fin m) : (((R k).val+(C (σ k)).val).toMul : ZMod d) =
      (r+(k.val:ZMod d)+1)*((u (σ k) : (ZMod d)ˣ):ZMod d) := by
    change ((ZMod.unitOfCoprime (r+k.val+1) (hc k) * u (σ k): (ZMod d)ˣ):ZMod d) = _
    rw [Units.val_mul,ZMod.coe_unitOfCoprime]
    simp only [Nat.cast_add,Nat.cast_one]
  apply Additive.toMul.injective
  apply Units.val_injective
  rw [hval i,hval j]
  exact hxy

#print axioms large_matching
end SunDistinctPowers.CyclicBlockTransfer

namespace SunDistinctPowers.CyclicBlockTransfer
open HallPaigeExclusion

/-- Use one uniform threshold for the finitely many small class sizes.
There is no need to bound B_m for m above the Hall–Paige threshold. -/
theorem block_matching_eventually (hMP : MuyesserPokrovskiyThm14.{0})
    (hSmall : ∀ m : ℕ, 3 ≤ m →
      ∃ B : ℕ, ∀ d r : ℕ, B < d.minFac →
        (∀ i : Fin m, Nat.Coprime (r+i.val+1) d) →
        ∀ x : Fin m → ZMod d, Function.Injective x →
          ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => (r+(i.val:ZMod d)+1)*x (σ i))) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ d r m : ℕ, 1 < d → n+1 < d.minFac →
      3 ≤ m → r+m ≤ n → ∀ x : Fin m → (ZMod d)ˣ, Function.Injective x →
        ∃ σ : Equiv.Perm (Fin m), Function.Injective
          (fun i => (r+(i.val:ZMod d)+1)*((x (σ i) : (ZMod d)ˣ):ZMod d)) := by
  classical
  let B (m : ℕ) := if hm : 3≤m then Classical.choose (hSmall m hm) else 0
  refine ⟨(Finset.range (mpThreshold hMP)).sup B,?_⟩
  intro n hn d r m hd hp hm hr x hx
  by_cases hbig : mpThreshold hMP≤m
  · exact large_matching hMP hd hm hbig (by omega) x hx
  · have hmem : m ∈ Finset.range (mpThreshold hMP) := Finset.mem_range.mpr (by omega)
    have hle : B m ≤ n := (Finset.le_sup hmem).trans hn
    have hB : Classical.choose (hSmall m hm) < d.minFac := by
      have he : B m = Classical.choose (hSmall m hm) := dif_pos hm
      omega
    refine Classical.choose_spec (hSmall m hm) d r hB
      (coprime_coefficients_of_minFac (by omega)) (fun i => (x i:ZMod d)) ?_
    exact Units.val_injective.comp hx

#print axioms block_matching_eventually
end SunDistinctPowers.CyclicBlockTransfer

