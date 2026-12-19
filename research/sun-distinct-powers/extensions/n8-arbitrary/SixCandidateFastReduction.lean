import SixCandidateDifferencesData

namespace SunDistinctPowers.EightLocal

attribute [local irreducible] weightProducts

/-- Mechanical candidate-list proof obligation. Splitting the modulus
range into contiguous blocks does not change the verified statement. -/
def SixFastCandidateRange : Prop :=
  ∀ d : Fin 1297, fastCandidateWith sixDifferencesData d.val = true

attribute [local irreducible] fastCandidateWith

theorem six_failure_in_fast_product_candidates (H : SixFastCandidateRange)
    {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (x : Fin 6 → (ZMod d)ˣ) (hx : Function.Injective x)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 6),
      Function.Injective (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d))) :
    d ∈ sixCompositeCandidates := by
  have hdp : ¬ d.Prime := by
    intro hP
    let : Fact d.Prime := ⟨hP⟩
    have hp9 : 9 < d := hmin.trans_le (Nat.minFac_le (by omega))
    have ht := @SunPower.ScaledValuation.six_prime_power_local d 0 _ hp9
    have he : d^(0+1) = d := pow_one d
    rw [he] at ht
    exact hn (ht (fun i => (x i : ZMod d)) (Units.val_injective.comp hx))
  have hle : d ≤ 1296 := by
    by_contra h
    exact hn (consecutive_matching_above_short_cutoff (by decide : 6≤6) (by decide)
      (by change 1296 < d; omega) hmin x hx)
  have hd64 : 64 < d := by
    have hs := Nat.minFac_sq_le_self (by omega : 0<d) hdp
    have hh : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
    rw [pow_two] at hs
    omega
  have hcop (a : ℕ) (ha : 0 < a) (hab : a ≤ 9) : Nat.Coprime d a :=
    Nat.coprime_of_lt_minFac ha.ne' (by omega)
  have hC : Nat.Coprime d 210 := by
    change Nat.Coprime d (2*3*5*7)
    exact (((hcop 2 (by decide) (by decide)).mul_right
      (hcop 3 (by decide) (by decide))).mul_right
        (hcop 5 (by decide) (by decide))).mul_right (hcop 7 (by decide) (by decide))
  obtain ⟨a,ha,b,hb,hlt,hv⟩ := bad_matching_divides_product_difference
    (by decide : 6≤6) (by decide) hd64 hmin x hx hn
  simp only [if_neg (by decide : (6 : ℕ) ≠ 8)] at ha hb
  have hr : fastCandidateWith sixDifferencesData d = true := H ⟨d,by omega⟩
  have hguard := sixDivisorGuard_true hd hle hmin hdp
  have hdiff : a-b ∈ productDifferences 6 4 :=
    @sub_mem_productDifferences 6 4 a b ha hb hlt
  rw [sixDifferencesData_eq] at hdiff
  exact @fastCandidateWith_sound sixDifferencesData d (a-b) hr hC hguard hdiff hv

#print axioms six_failure_in_fast_product_candidates
end SunDistinctPowers.EightLocal
