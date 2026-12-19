import Mathlib

/-! The exact scalar colour truncation and its averaged consequence, and
the independent single-column insertion lemma. The averaged statement
takes the scaled factorial moments of the permutation sample as inputs. -/

open scoped BigOperators
namespace DensePrime.BonferroniInsertion

def truncate (x : ℚ) : ℚ :=
  x*(x-1)/2-x*(x-1)*(x-2)/3+x*(x-1)*(x-2)*(x-3)/8

theorem truncate_indicator (x : ℕ) :
    (if 2 ≤ x then 1 else 0 : ℚ) ≤ truncate x := by
  by_cases hx : x < 4
  · interval_cases x <;> norm_num [truncate]
  · have hq : (4:ℚ) ≤ x := by exact_mod_cast (by omega : 4 ≤ x)
    have he : truncate x - 1 =
        ((x:ℚ)-2)*(x-3)*(x-4)*(3*x+1)/24 := by unfold truncate; ring
    have hh : 0 ≤ ((x:ℚ)-2)*(x-3)*(x-4)*(3*x+1)/24 :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)) (by linarith)) (by norm_num)
    rw [if_pos (by omega)]
    linarith only [he, hh]

def pair (x : ℚ) : ℚ := x*(x-1)/2

def scaledMoment (k h : ℚ) : ℚ :=
  pair h - h*(h-1)*(h-2)/(3*(k-2)) +
    h*(h-1)*(h-2)*(h-3)/(8*(k-2)*(k-3))

theorem scaled_colour_bound (k h : ℕ) (hk : 5 ≤ k) (hh : h ≤ k) :
    scaledMoment k h ≤ pair h - 2/(3*((k:ℚ)-2))*(2*pair h-h) := by
  let K : ℚ := k
  let H : ℚ := h
  have hkq : 5 ≤ K := by change (5:ℚ) ≤ (k:ℚ); exact_mod_cast hk
  have hhq : H ≤ K := by change (h:ℚ) ≤ (k:ℚ); exact_mod_cast hh
  have hd : 0 < K-3 := by linarith
  have hd' : 0 < 3*(K-2) := by linarith
  change scaledMoment K H ≤ pair H - 2/(3*(K-2))*(2*pair H-H)
  by_cases hs : h < 3
  · dsimp only [H]
    interval_cases h <;> norm_num [scaledMoment,pair]
    exact div_nonneg (by norm_num) (le_of_lt hd')
  · have hh₃ : 3 ≤ H := by change (3:ℚ) ≤ (h:ℚ); exact_mod_cast (by omega : 3 ≤ h)
    have hD : 0 < 8*(K-3) := by linarith
    let B := 1-3*(H-3)/(8*(K-3))
    have hB : 2 ≤ (H-1)*B := by
      by_cases h3 : h = 3
      · norm_num [H,h3,B]
      · by_cases h4 : h = 4
        · have hq : 3*(H-3)/(8*(K-3)) ≤ 3/16 := by
            apply (div_le_iff₀ hD).2
            have he : H = 4 := by norm_num [H,h4]
            rw [he]
            linarith only [hkq]
          have he : H = 4 := by norm_num [H,h4]
          unfold B
          rw [he] at hq ⊢
          linarith only [hq]
        · have h5 : (5:ℚ) ≤ H := by change (5:ℚ) ≤ (h:ℚ); exact_mod_cast (by omega : 5 ≤ h)
          have hq : 3*(H-3)/(8*(K-3)) ≤ 3/8 := by
            apply (div_le_iff₀ hD).2
            linarith only [hhq]
          have hb : 5/8 ≤ B := by unfold B; linarith only [hq]
          nlinarith only [mul_nonneg (show 0 ≤ H-5 by linarith)
            (show 0 ≤ B-5/8 by linarith),h5,hb]
    have he : scaledMoment K H -
        (pair H - 2/(3*(K-2))*(2*pair H-H)) =
        H*(H-2)*(2-(H-1)*B)/(3*(K-2)) := by
      unfold scaledMoment pair B
      field_simp [ne_of_gt hd,ne_of_gt hd',show K-2 ≠ 0 by linarith]
      <;> ring
    have hsign : H*(H-2)*(2-(H-1)*B)/(3*(K-2)) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith)) (by linarith))
        (le_of_lt hd')
    linarith only [he,hsign]

/-- Formula (1), when the actual geometric sample supplies the scaled
factorial moments and each sample fails. -/
theorem bonferroni_lower {Z Ω : Type*} [Fintype Z] [Fintype Ω] [Nonempty Ω]
    (k : ℕ) (hk : 5 ≤ k) (h : Z → ℕ) (T : Ω → Z → ℕ)
    (hh : ∀ z, h z ≤ k)
    (htotal : (∑ z, (h z : ℚ)) = (k:ℚ)*(k:ℚ))
    (hfail : ∀ ω, ∃ z, 2 ≤ T ω z)
    (hmoment : ∀ z, ((k:ℚ)*(k-1)/Fintype.card Ω)*(∑ ω, truncate (T ω z)) =
      scaledMoment k (h z)) :
    (k:ℚ)*(k-1) + 2*k*(k-2)/(3*k-10) ≤ ∑ z, pair (h z) := by
  classical
  let K : ℚ := k
  let N := K*(K-1)
  let S := ∑ z, pair (h z)
  let D := 3*(K-2)
  have hkq : 5 ≤ K := by change (5:ℚ) ≤ (k:ℚ); exact_mod_cast hk
  have hD : 0 < D := by unfold D; linarith
  have hD' : 0 < 3*K-10 := by linarith
  have hN : 0 ≤ N := by unfold N; exact mul_nonneg (by linarith) (by linarith)
  have hn : 0 < (Fintype.card Ω : ℚ) := by
    exact_mod_cast Fintype.card_pos
  have hp : ∀ ω, (1:ℚ) ≤ ∑ z, truncate (T ω z) := by
    intro ω
    obtain ⟨z,hz⟩ := hfail ω
    have h₁ : 1 ≤ truncate (T ω z) := by simpa [hz] using truncate_indicator (T ω z)
    have h₂ : ∀ a ∈ (Finset.univ : Finset Z), 0 ≤ truncate (T ω a) := by
      intro a _
      have hs := truncate_indicator (T ω a)
      split at hs <;> linarith
    exact h₁.trans (Finset.single_le_sum h₂ (Finset.mem_univ z))
  have hcount : (Fintype.card Ω : ℚ) ≤ ∑ ω, ∑ z, truncate (T ω z) := by
    have hg := Finset.sum_le_sum (s := (Finset.univ : Finset Ω)) (fun ω _ => hp ω)
    simpa using hg
  have hcover : N ≤ ∑ z, scaledMoment K (h z) := by
    calc
      N = (N/Fintype.card Ω)*(Fintype.card Ω : ℚ) := by
        field_simp [ne_of_gt hn]
      _ ≤ (N/Fintype.card Ω)*(∑ ω, ∑ z, truncate (T ω z)) :=
        mul_le_mul_of_nonneg_left hcount (div_nonneg hN (le_of_lt hn))
      _ = ∑ z, scaledMoment K (h z) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun z _ => hmoment z)
  have hlinear : (∑ z, scaledMoment K (h z)) ≤ S - 2/D*(2*S-K*K) := by
    calc
      _ ≤ ∑ z, (pair (h z)-2/D*(2*pair (h z)-(h z:ℚ))) :=
        Finset.sum_le_sum (fun z _ => scaled_colour_bound k (h z) hk (hh z))
      _ = _ := by
        rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
        exact congrArg (fun z => S - 2/D*(2*S-z)) htotal
  have hm := mul_le_mul_of_nonneg_left (hcover.trans hlinear) (le_of_lt hD)
  have he : D*(S-2/D*(2*S-K*K)) = D*S-2*(2*S-K*K) := by
    field_simp [ne_of_gt hD]
    <;> ring
  rw [he] at hm
  have hx : 2*K*(K-2) ≤ (S-N)*(3*K-10) := by
    dsimp only [D,N] at hm ⊢
    nlinarith only [hm]
  change N+2*K*(K-2)/(3*K-10) ≤ S
  have ho := (div_le_iff₀ hD').mpr hx
  linarith only [ho]

/-- The row of the old column after inserting into the vacant position. -/
def placed {k : ℕ} (i : Fin (k+1)) (j : Fin k) : Fin (k+1) :=
  if i.val ≤ j.val then ⟨j.val+1, by omega⟩ else ⟨j.val, by omega⟩

def position {k : ℕ} (i : Fin (k+1)) : Option (Fin k) → Fin (k+1)
  | none => i
  | some j => placed i j

theorem placed_injective_no_new {k : ℕ} (i : Fin (k+1)) :
    Function.Injective (placed i) ∧ ∀ j, placed i j ≠ i := by
  constructor
  · intro j l h
    apply Fin.ext
    have hv := congrArg Fin.val h
    by_cases hj : i.val ≤ j.val <;> by_cases hl : i.val ≤ l.val <;>
      simp [placed,hj,hl] at hv <;> omega
  · intro j h
    have hv := congrArg Fin.val h
    by_cases hj : i.val ≤ j.val <;> simp [placed,hj] at hv <;> omega

theorem position_bijective {k : ℕ} (i : Fin (k+1)) : Function.Bijective (position i) := by
  have hp := placed_injective_no_new i
  constructor
  · intro a b he
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact (hp.2 j he.symm).elim
    | some j =>
      cases b with
      | none => exact (hp.2 j he).elim
      | some l => exact congrArg some (hp.1 he)
  · intro x
    by_cases h : x=i
    · exact ⟨none,h.symm⟩
    have hn : x.val ≠ i.val := fun e => h (Fin.ext e)
    by_cases hl : x.val < i.val
    · let j : Fin k := ⟨x.val,by omega⟩
      refine ⟨some j,Fin.ext ?_⟩
      change (placed i j).val=x.val
      simp [placed,j,not_le.mpr hl]
    · let j : Fin k := ⟨x.val-1,by omega⟩
      have hj : i.val ≤ x.val-1 := by omega
      refine ⟨some j,Fin.ext ?_⟩
      change (placed i j).val=x.val
      simp [placed,j,hj]
      omega

/-- A fixed old column forbids at most one insert position. The gain
hypothesis is the uniqueness of its positive rational collision label. -/
theorem unique_forbidden {k : ℕ} {Z : Type*} (w : Fin (k+1) → ℚ)
    (hw : StrictMono w) (hp : ∀ i, 0 < w i)
    (added : Fin (k+1) → Z) (ha : Function.Injective added)
    (old : Fin (k+1) → Fin k → Z) (gain : Fin k → ℚ)
    (hg : ∀ i j, added i = old (placed i j) j → gain j = w (placed i j)/w i)
    (j : Fin k) {i l : Fin (k+1)}
    (hi : added i = old (placed i j) j) (hl : added l = old (placed l j) j) : i=l := by
  have below (a : Fin (k+1)) (ha : a.val ≤ j.val) : a < placed a j := by
    change a.val < (placed a j).val
    simp [placed,ha] <;> omega
  have above (a : Fin (k+1)) (ha : ¬ a.val ≤ j.val) : placed a j < a := by
    change (placed a j).val < a.val
    simp [placed,ha] <;> omega
  have big (a : Fin (k+1)) (h₁ : a.val ≤ j.val)
      (h₂ : added a = old (placed a j) j) : 1 < gain j := by
    rw [hg a j h₂,lt_div_iff₀ (hp a),one_mul]
    exact hw (below a h₁)
  have small (a : Fin (k+1)) (h₁ : ¬ a.val ≤ j.val)
      (h₂ : added a=old (placed a j) j) : gain j < 1 := by
    rw [hg a j h₂,div_lt_iff₀ (hp a),one_mul]
    exact hw (above a h₁)
  by_cases h₁ : i.val ≤ j.val <;> by_cases h₂ : l.val ≤ j.val
  · apply ha
    rw [hi,hl,show placed i j=placed l j by apply Fin.ext; simp [placed,h₁,h₂]]
  · exact ((not_lt_of_gt (big i h₁ hi)) (small l h₂ hl)).elim
  · exact ((not_lt_of_gt (big l h₂ hl)) (small i h₁ hi)).elim
  · apply ha
    rw [hi,hl,show placed i j=placed l j by apply Fin.ext; simp [placed,h₁,h₂]]

/-- If the old order is collision-free after removing any row, insert the
new column. Injectivity of its row colours and a fixed rational gain per
old column are the only additional collision hypotheses. -/
theorem single_column_insertion {k : ℕ} {Z : Type*} (w : Fin (k+1) → ℚ)
    (hw : StrictMono w) (hp : ∀ i, 0 < w i)
    (added : Fin (k+1) → Z) (ha : Function.Injective added)
    (old : Fin (k+1) → Fin k → Z) (gain : Fin k → ℚ)
    (hg : ∀ i j, added i = old (placed i j) j → gain j = w (placed i j)/w i)
    (hOld : ∀ i, Function.Injective (fun j => old (placed i j) j)) :
    ∃ i : Fin (k+1), Function.Bijective (position i) ∧
      Function.Injective (fun j : Option (Fin k) =>
        match j with | none => added i | some j => old (placed i j) j) := by
  classical
  have hex : ∃ i, ∀ j, added i ≠ old (placed i j) j := by
    by_contra! hn
    choose f hf using hn
    have hfi : Function.Injective f := by
      intro i l h
      exact unique_forbidden w hw hp added ha old gain hg (f i) (hf i) (by simpa [h] using hf l)
    have hc := Fintype.card_le_of_injective f hfi
    simp only [Fintype.card_fin] at hc
    omega
  obtain ⟨i,hi⟩ := hex
  refine ⟨i,position_bijective i,?_⟩
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j => exact (hi j h).elim
  | some j =>
    cases b with
    | none => exact (hi j h.symm).elim
    | some l => exact congrArg some (hOld i h)

#print axioms truncate_indicator
#print axioms scaled_colour_bound
#print axioms bonferroni_lower
#print axioms position_bijective
#print axioms unique_forbidden
#print axioms single_column_insertion

end DensePrime.BonferroniInsertion
