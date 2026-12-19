import FiveUnion
import FivePrimePower

namespace SunDistinctPowers.EightLocal

private abbrev Slot := Fin 5
private abbrev Event := Slot × Slot × Slot × Slot
private def doubled (i j : Slot) : Prop := (i=0 ∧ j=1) ∨ (i=1 ∧ j=0)
private instance (i j : Slot) : Decidable (doubled i j) := by
  unfold doubled
  infer_instance

set_option maxRecDepth 20000 in
private theorem ordinary_ratios :
    ∀ i j k l : Slot, i ≠ j → k ≠ l → ¬ doubled i j → ¬ doubled k l →
      (j.val+1)*(k.val+1)=(l.val+1)*(i.val+1) → i=k ∧ j=l := by decide

theorem five_zmod_large {d : ℕ} (hd : 25 < d)
    (hcop : ∀ i : Slot, Nat.Coprime (i.val+1) d)
    (x : Slot → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm Slot, Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  classical
  let W (i : Slot) := ZMod.unitOfCoprime (i.val+1) (hcop i)
  have hW (i : Slot) : (W i : ZMod d) = ((i.val+1 : ℕ) : ZMod d) :=
    ZMod.coe_unitOfCoprime _ _
  have h1 : W 0 = 1 := by
    apply Units.val_injective
    rw [hW] <;> exact Nat.cast_one
  have Hb (i j : Slot) : (i.val+1)*(j.val+1) < d := by
    apply lt_of_le_of_lt _ hd
    exact (Nat.mul_le_mul (by have := i.isLt; omega)
      (by have := j.isLt; omega) : (i.val+1)*(j.val+1) ≤ 5*5)
  let tag (e : Event) : Slot := if e.1=0 then e.2.2.1 else e.2.2.2
  have ho : ∀ {i j k l a b : Slot}, i ≠ j → k ≠ l →
      ¬ doubled i j → ¬ doubled k l →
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
    apply ordinary_ratios _ _ _ _ hij hkl hn hm
    simpa only [ZMod.val_natCast_of_lt (Hb j k), ZMod.val_natCast_of_lt (Hb l i)] using h'
  have hspec : ∀ {e f : Event},
      e.1 ≠ e.2.1 → e.2.2.1 < e.2.2.2 → doubled e.1 e.2.1 →
      W e.1 * x e.2.2.1 = W e.2.1 * x e.2.2.2 →
      f.1 ≠ f.2.1 → f.2.2.1 < f.2.2.2 → doubled f.1 f.2.1 →
      W f.1 * x f.2.2.1 = W f.2.1 * x f.2.2.2 →
      tag e = tag f → e = f := by
    rintro ⟨i,j,a,b⟩ ⟨k,l,c,e⟩ _ hab hs he _ hce ht hf htag
    rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases ht with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals simp only [tag, if_pos rfl, show (1 : Slot) ≠ 0 by decide, if_false,
      h1, one_mul] at htag he hf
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

  obtain ⟨s,hs⟩ := five_union_count (fun i a => W i * x a) doubled (@ho) tag (@hspec)
  refine ⟨s,?_⟩
  intro i j h
  apply hs
  apply Units.val_injective
  simpa only [Units.val_mul,hW] using h

theorem five_zmod_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Slot → (ZMod d)ˣ) (hx : Function.Injective x) :
    ∃ s : Equiv.Perm Slot, Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (s i) : ZMod d)) := by
  by_cases hlarge : 25 < d
  · apply five_zmod_large hlarge _ x hx
    intro i
    exact (Nat.coprime_of_lt_minFac (by omega) (by have := i.isLt; omega)).symm
  · have hp : d.Prime := by
      by_contra hn
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < d) hn
      have hlarge : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
      rw [pow_two] at hsq
      omega
    let : Fact d.Prime := ⟨hp⟩
    have hdp : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have hh := @SunPower.ScaledValuation.five_prime_power_local d 0 _ hdp
    have he : d^(0+1) = d := pow_one d
    rw [he] at hh
    exact hh (fun i => (x i : ZMod d)) (Units.val_injective.comp hx)

#print axioms five_zmod_large
#print axioms five_zmod_all_allowed
end SunDistinctPowers.EightLocal
