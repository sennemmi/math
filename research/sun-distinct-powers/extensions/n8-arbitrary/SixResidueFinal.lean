import SixResidueRange
import SixListedDispatch

namespace SunDistinctPowers.EightLocal

attribute [local irreducible] weightProducts

/-- Every failed six-column matching has a listed modulus. The
exact residue certificate excludes all remaining composite moduli,
and the large-modulus and prime-power arguments need no search. -/
theorem six_failure_in_verified_candidate_list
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
  have hElig : eligibleSixModulus d = true := by
    simp [eligibleSixModulus, sixDivisorGuard_true hd hle hmin hdp]
    exact hC
  rcases six_candidate_or_distinct_residues hle hElig with h|h
  · exact h
  · have hn' : ((weightProductsList 6 4).map fun t => t % d).Nodup := by
      rw [sixProductData_eq]
      exact h
    exact (six_residues_disallow_difference hn' ha hb hlt hv).elim

theorem six_unit_matching_all_allowed {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac) :
    ConsecutiveUnitMatching d 6 := by
  intro x hx
  by_contra hn
  exact hn (matching_from_six_candidate_list
    (six_failure_in_verified_candidate_list hd hmin x hx hn) x hx)

def MixedFiniteSevenEightCoverage : Prop :=
  ∀ (m : Fin 9) (d : Fin 32768), 7 ≤ m.val → 1 < d.val → 9 < d.val.minFac →
    ¬ PositivePrimePower d.val → ConsecutiveUnitMatching d.val m.val

theorem distinct_powers_eight_of_seven_eight_coverage {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9))
    (H7 : MixedFiniteSevenEightCoverage) : SunDistinctPowers.DistinctPowersAt 8 G := by
  apply distinct_powers_eight_of_mixed_finite_coverage h
  intro m d hm hd hmin hpp
  obtain h6|h7 : m.val = 6 ∨ 7 ≤ m.val := by omega
  · rw [h6]
    exact six_unit_matching_all_allowed hd hmin
  · exact H7 m d h7 hd hmin hpp

#print axioms six_failure_in_verified_candidate_list
#print axioms six_unit_matching_all_allowed
#print axioms distinct_powers_eight_of_seven_eight_coverage
end SunDistinctPowers.EightLocal
