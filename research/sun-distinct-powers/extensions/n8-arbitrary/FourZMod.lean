import FourUnion
import FourPrimePower

namespace SunDistinctPowers.EightLocal

private abbrev Slot := Fin 4
private abbrev Event := Slot × Slot × Slot × Slot
private def doubled (o : Fin 2) (i j : Slot) : Prop :=
  o = 0 ∧ ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0))
private def Wt (o : Fin 2) (i : Slot) : ℕ := 1+4*o.val+i.val
private instance (o : Fin 2) (i j : Slot) : Decidable (doubled o i j) := by
  unfold doubled
  infer_instance

set_option maxRecDepth 20000 in
private theorem ordinary_ratios :
    ∀ (o : Fin 2) (i j k l : Slot), i ≠ j → k ≠ l → ¬ doubled o i j → ¬ doubled o k l →
      Wt o j * Wt o k = Wt o l * Wt o i → i=k ∧ j=l := by decide

private theorem four_zmod_large {d : ℕ} (hd : 64 < d) (o : Fin 2)
    (hcop : ∀ i : Slot, Nat.Coprime (Wt o i) d)
    (x : Slot → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm Slot, Function.Injective
      (fun i => ((Wt o i : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  classical
  let W (i : Slot) := ZMod.unitOfCoprime (Wt o i) (hcop i)
  have hW (i : Slot) : (W i : ZMod d) = ((Wt o i : ℕ) : ZMod d) :=
    ZMod.coe_unitOfCoprime _ _
  have h1 (ho : o=0) : W 0 = 1 := by
    apply Units.val_injective
    rw [hW,ho]
    exact Nat.cast_one
  have Hb (i j : Slot) : Wt o i * Wt o j < d := by
    apply lt_of_le_of_lt _ hd
    have hw (k : Slot) : Wt o k ≤ 8 := by
      unfold Wt
      have := o.isLt
      have := k.isLt
      omega
    exact Nat.mul_le_mul (hw i) (hw j)
  let tag (e : Event) : Slot := if e.1=0 then e.2.2.1 else e.2.2.2
  have ho : ∀ {i j k l a b : Slot}, i ≠ j → k ≠ l →
      ¬ doubled o i j → ¬ doubled o k l →
      W i * x a = W j * x b → W k * x a = W l * x b → i = k ∧ j = l := by
    intro i j k l a b hij hkl hn hm he hf
    have he' : x a / x b = W j / W i := by
      apply div_eq_div_iff_mul_eq_mul.mpr
      simpa only [mul_comm] using he
    have hf' : x a / x b = W l / W k := by
      apply div_eq_div_iff_mul_eq_mul.mpr
      simpa only [mul_comm] using hf
    have hh := div_eq_div_iff_mul_eq_mul.mp (he'.symm.trans hf')
    have h := congrArg (fun z : (ZMod d)ˣ => (z : ZMod d)) hh
    simp only [Units.val_mul,hW,← Nat.cast_mul] at h
    have h' := congrArg ZMod.val h
    apply ordinary_ratios _ _ _ _ _ hij hkl hn hm
    simpa only [ZMod.val_natCast_of_lt (Hb j k), ZMod.val_natCast_of_lt (Hb l i)] using h'
  have hspec : ∀ {e f : Event},
      e.1 ≠ e.2.1 → e.2.2.1 < e.2.2.2 → doubled o e.1 e.2.1 →
      W e.1 * x e.2.2.1 = W e.2.1 * x e.2.2.2 →
      f.1 ≠ f.2.1 → f.2.2.1 < f.2.2.2 → doubled o f.1 f.2.1 →
      W f.1 * x f.2.2.1 = W f.2.1 * x f.2.2.2 →
      tag e = tag f → e = f := by
    rintro ⟨i,j,a,b⟩ ⟨k,l,c,e⟩ _ hab hs he _ hce ht hf htag
    obtain ⟨ho,hs⟩ := hs
    obtain ⟨_,ht⟩ := ht
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp only [tag, if_pos rfl, show (1 : Slot) ≠ 0 by decide, if_false,
      h1 ho, one_mul] at htag he hf
    · subst c
      have hh : b=e := hx (mul_left_cancel (he.symm.trans hf))
      subst e
      rfl
    · subst e
      have hh : b=c := hx (mul_left_cancel (he.symm.trans hf.symm))
      subst c
      exact (lt_asymm hab hce).elim
    · subst c
      have hh : a=e := hx (mul_left_cancel (he.trans hf))
      subst e
      exact (lt_asymm hab hce).elim
    · subst e
      have hh : a=c := hx (mul_left_cancel (he.trans hf.symm))
      subst c
      rfl

  obtain ⟨s,hs⟩ := four_union_count (fun i a => W i * x a) (doubled o) (@ho) tag (@hspec)
  refine ⟨s,?_⟩
  intro i j h
  apply hs
  apply Units.val_injective
  simpa only [Units.val_mul,hW] using h

/-- Both four-slot blocks work for every admissible order. No
finite mixed-modulus search is used. -/
theorem four_zmod_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (o : Fin 2) (x : Slot → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm Slot, Function.Injective
      (fun i => ((1+4*o.val+i.val : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  by_cases hlarge : 64 < d
  · apply four_zmod_large hlarge o _ x hx
    intro i
    have ho := o.isLt
    have hi := i.isLt
    exact (Nat.coprime_of_lt_minFac (by unfold Wt; omega) (by unfold Wt; omega)).symm
  · have hp : d.Prime := by
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < d) hn
      have hh : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two] at hsq
      omega
    let : Fact d.Prime := ⟨hp⟩
    have hdp : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have he : d^(0+1) = d := pow_one d
    fin_cases o
    · have hh := @SunPower.ScaledValuation.four_low_prime_power d 0 _ hdp
      rw [he] at hh
      exact hh (fun i => (x i : ZMod d)) (Units.val_injective.comp hx)
    · have hh := @SunPower.ScaledValuation.four_high_prime_power d 0 _ hdp
      rw [he] at hh
      exact hh (fun i => (x i : ZMod d)) (Units.val_injective.comp hx)

#print axioms four_zmod_all_allowed
end SunDistinctPowers.EightLocal