import SevenEightChainData

namespace SunDistinctPowers.EightLocal.SevenEightChains

theorem coprime210 {d : ℕ} (hmin : 9 < d.minFac) : Nat.Coprime d 210 := by
  have h (a : ℕ) (ha : 1 < a) (hab : a ≤ 9) : Nat.Coprime d a :=
    Nat.coprime_of_lt_minFac (by omega) (by omega)
  change Nat.Coprime d (2*3*5*7)
  exact (((h 2 (by decide) (by decide)).mul_right (h 3 (by decide) (by decide))).mul_right
    (h 5 (by decide) (by decide))).mul_right (h 7 (by decide) (by decide))

private theorem coprimeFactor {d h : ℕ} (hc : Nat.Coprime d (210^12))
    (hf : h ∣ 210^12) : Nat.Coprime d h := by
  exact hc.of_dvd_right hf

private theorem cancelFactor {d g k : ℕ}
    (h : Nat.Coprime d g) (hv : d ∣ k*g) : d ∣ k := by
  exact h.dvd_of_dvd_mul_right hv

theorem gap_sound {d u v : ℕ} (hd : 64 < d) (hc : Nat.Coprime d 210)
    (hg : gapOK u v) : (u : ZMod d) ≠ (v : ZMod d) := by
  intro he
  let n := max u v - min u v
  let g := Nat.gcd n (210^12)
  obtain ⟨hp,hl⟩ : 0 < n/g ∧ n/g ≤ 64 := hg
  have hn : n/g*g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hcop : Nat.Coprime d g := coprimeFactor (hc.pow_right 12) (Nat.gcd_dvd_right _ _)
  have hv : d ∣ n := by
    have hm : u ≡ v [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    rcases le_total u v with hh|hh
    · simpa [n,max_eq_right hh,min_eq_left hh] using (Nat.modEq_iff_dvd' hh).mp hm
    · simpa [n,max_eq_left hh,min_eq_right hh] using (Nat.modEq_iff_dvd' hh).mp hm.symm
  exact (not_le_of_gt (lt_of_le_of_lt hl hd))
    (Nat.le_of_dvd hp (cancelFactor hcop (by simpa only [hn] using hv)))

private theorem ordered_injective {n : ℕ} {R : Type} {f : Fin n → R}
    (h : ∀ i j, i < j → f i ≠ f j) : Function.Injective f := by
  intro i j he
  by_contra hn
  rcases lt_or_gt_of_ne hn with hij|hji
  · exact h _ _ hij he
  · exact h _ _ hji he.symm

private theorem match_from_wt {d : ℕ} (f : Fin 8 → (ZMod d)ˣ) (w : Weights)
    (hw : orderedDistinct w)
    (h : ∀ i j : Fin 8, i < j →
      (wt w i : ZMod d) * f i ≠ (wt w j : ZMod d) * f j) :
    ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => residueCell f i (σ i)) := by
  let e := Equiv.ofBijective w
    (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨ordered_injective hw,rfl⟩)
  refine ⟨e.symm,?_⟩
  have hi := ordered_injective h
  intro i j hEq
  have h' : (wt w (e.symm i) : ZMod d) * f (e.symm i) =
      (wt w (e.symm j) : ZMod d) * f (e.symm j) := by
    have he (a : Fin 8) : w (e.symm a) = a := e.apply_symm_apply a
    simpa [wt,he,residueCell] using hEq
  exact e.symm.injective (hi h')

def layout {U : Type*} [Monoid U] (T : U) (a : ℕ) (z t : U)
    {n : ℕ} (k : Fin n) : U :=
  if k.val < a then T^k.val*z else T^(k.val-a)*t

theorem units_pow_cast {d : ℕ} (z : (ZMod d)ˣ) (k : ℕ) :
    ((z^k : (ZMod d)ˣ) : ZMod d) = (z : ZMod d)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Units.val_mul,ih,pow_succ]

private theorem cancel_unit_right {d : ℕ} (z : (ZMod d)ˣ) {u v : ZMod d}
    (h : u*(z : ZMod d)=v*(z : ZMod d)) : u=v := by
  have h' := congrArg (fun a : ZMod d => a*((z⁻¹ : (ZMod d)ˣ) : ZMod d)) h
  simpa [mul_assoc,← Units.val_mul] using h'

private theorem layout_left {d a n : ℕ} (T : (ZMod d)ˣ) (hT : (T : ZMod d) = 2)
    (z t : (ZMod d)ˣ) (i : Fin n) (hi : i.val < a) :
    ((layout T a z t i : (ZMod d)ˣ) : ZMod d) = ((2^i.val : ℕ) : ZMod d)*z := by
  simp [layout,hi,Units.val_mul,units_pow_cast,hT,Nat.cast_pow]

private theorem layout_right {d a n : ℕ} (T : (ZMod d)ˣ) (hT : (T : ZMod d) = 2)
    (z t : (ZMod d)ˣ) (i : Fin n) (hi : a ≤ i.val) :
    ((layout T a z t i : (ZMod d)ˣ) : ZMod d) = ((2^(i.val-a) : ℕ) : ZMod d)*t := by
  simp [layout,not_lt.mpr hi,Units.val_mul,units_pow_cast,hT,Nat.cast_pow]

theorem one_or_two_chain_match {d a : ℕ} (hd : 64 < d) (hmin : 9 < d.minFac)
    (T : (ZMod d)ˣ) (hT : (T : ZMod d) = 2) (z t : (ZMod d)ˣ)
    (ha : a=8 ∨ (1 ≤ a ∧ a ≤ 4)) :
    ∃ σ : Equiv.Perm (Fin 8), Function.Injective
      (fun i => residueCell (layout T a z t) i (σ i)) := by
  letI : NeZero d := ⟨by omega⟩
  have hc := coprime210 hmin
  have hsame (w : Weights) (hw : insideOK a w) {i j : Fin 8} (hij : i<j)
      (hs : i.val < a ↔ j.val < a) :
      (wt w i : ZMod d) * layout T a z t i ≠ (wt w j : ZMod d) * layout T a z t j := by
    have hv := gap_sound hd hc (hw.2 i j hij hs)
    intro he
    apply hv
    by_cases hi : i.val<a
    · have hj := hs.mp hi
      rw [layout_left T hT z t i hi,layout_left T hT z t j hj] at he
      simp only [cp,if_pos hi,if_pos hj,one_mul,Nat.cast_mul]
      exact cancel_unit_right z (by simpa only [mul_assoc] using he)
    · have hj : ¬ j.val<a := fun h => hi (hs.mpr h)
      rw [layout_right (a:=a) T hT z t i (by omega),layout_right (a:=a) T hT z t j (by omega)] at he
      simp only [cp,if_neg hi,if_neg hj,one_mul,Nat.cast_mul]
      exact cancel_unit_right t (by simpa only [mul_assoc] using he)
  rcases ha with rfl|ha
  · refine match_from_wt _ oneW oneW_OK.1 (fun i j hij => hsame oneW oneW_OK hij ?_)
    exact iff_of_true i.isLt j.isLt
  · obtain ⟨w,hw,hreply⟩ := doubleTable ha
    by_cases hex : ∃ i j : Fin 8, i.val<a ∧ a≤j.val ∧
        (wt w i : ZMod d) * layout T a z t i = (wt w j : ZMod d) * layout T a z t j
    · obtain ⟨i,j,hi,hj,hh⟩ := hex
      obtain ⟨v,hv⟩ := hreply i j hi hj
      let U := wt w i * 2^i.val
      let V := wt w j * 2^(j.val-a)
      have hz : (U : ZMod d)*z = (V : ZMod d)*t := by
        rw [layout_left T hT z t i hi,layout_right T hT z t j hj] at hh
        simpa [U,V,Nat.cast_mul,mul_assoc] using hh
      have hcv (k : Fin 8) : (V : ZMod d)*layout T a z t k = (cp a V U k : ZMod d)*z := by
        by_cases hk : k.val<a
        · rw [layout_left T hT z t k hk,cp,if_pos hk]
          simp only [Nat.cast_mul,mul_assoc]
        · rw [layout_right (a:=a) T hT z t k (by omega),cp,if_neg hk]
          calc
            (V : ZMod d) * ((2^(k.val-a) : ℕ) * (t : ZMod d)) =
                ((2^(k.val-a) : ℕ) : ZMod d) * ((V : ZMod d)*t) := by ac_rfl
            _ = _ := by rw [← hz]; simp only [Nat.cast_mul] <;> ac_rfl
      refine match_from_wt _ v hv.1 (fun k l hkl he => ?_)
      apply gap_sound hd hc (hv.2 k l hkl)
      have h := congrArg (fun x : ZMod d => (V : ZMod d)*x) he
      have h₁ (s : Fin 8) : (V : ZMod d) * ((wt v s : ZMod d)*layout T a z t s) =
          ((wt v s * cp a V U s : ℕ) : ZMod d)*z := by
        calc
          _ = (wt v s : ZMod d)*((V : ZMod d)*layout T a z t s) := by ac_rfl
          _ = (wt v s : ZMod d)*((cp a V U s : ZMod d)*z) := by rw [hcv]
          _ = _ := by simp only [Nat.cast_mul,mul_assoc]
      rw [h₁,h₁] at h
      exact cancel_unit_right z h
    · refine match_from_wt _ w hw.1 (fun i j hij => ?_)
      have hval : i.val < j.val := hij
      by_cases hi : i.val<a
      · by_cases hj : j.val<a
        · exact hsame w hw hij (iff_of_true hi hj)
        · exact fun h => hex ⟨i,j,hi,by omega,h⟩
      · have hj : ¬ j.val<a := by omega
        exact hsame w hw hij (iff_of_false hi hj)

#print axioms one_or_two_chain_match
end SunDistinctPowers.EightLocal.SevenEightChains
