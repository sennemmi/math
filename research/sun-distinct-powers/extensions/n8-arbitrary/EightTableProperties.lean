import EightWeightLayouts

namespace SunDistinctPowers.EightLocal

private theorem table_increasing :
    ∀ n : Fin 9, (permittedWeights n.val).all (fun b => decide (b.Pairwise (· < ·))) = true :=
  by decide

theorem permitted_weights_increasing {n : ℕ} (hn : n ≤ 8)
    {b : List ℕ} (hb : b ∈ permittedWeights n) : b.Pairwise (· < ·) := by
  exact of_decide_eq_true (List.all_eq_true.mp (table_increasing ⟨n,by omega⟩) b hb)

private theorem table_pair_diff_dvd :
    ∀ i j : Fin 9, [i.val,j.val] ∈ permittedWeights 2 →
      j.val*j.val-i.val*i.val ∣ 30240 := by decide

theorem pair_table_coprime {q i j : ℕ} (hq : 9 < q.minFac) (hi : i ≤ 8) (hj : j ≤ 8)
    (h : [i,j] ∈ permittedWeights 2) : Nat.Coprime (j*j-i*i) q := by
  apply Nat.Coprime.of_dvd_left (table_pair_diff_dvd ⟨i,by omega⟩ ⟨j,by omega⟩ h)
  have he : (30240 : ℕ) = 2^5*3^3*5*7 := by decide
  rw [he]
  have h2 : Nat.Coprime 2 q := (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm
  have h3 : Nat.Coprime 3 q := (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm
  have h5 : Nat.Coprime 5 q := (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm
  have h7 : Nat.Coprime 7 q := (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm
  exact ((((h2.pow_left _).mul_left (h3.pow_left _)).mul_left h5).mul_left h7)

#print axioms permitted_weights_increasing
#print axioms pair_table_coprime
end SunDistinctPowers.EightLocal
