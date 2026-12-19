import DensePrimeNormalBoardRowCounts
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The exact heterogeneous clique inequality in the linear regime.
This independent numerical/colour-energy layer assumes only the aggregate
bound on each column. The linear geometry has to supply that bound. -/
namespace DensePrime.LinearBoardBound

open DensePrime.CliqueBoard DensePrime.NormalBoardLoads DensePrime.NormalBoardCounts
open DensePrime.NormalBoardRowCounts
open scoped BigOperators

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ] [Fintype Γ]

private theorem row_square (q : ι → ι → Γ) (r : ι) (C : ℝ)
    (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j))
    (col : ∀ j, ((colLine q j).card : ℝ) ≤ C) :
    ((rowLine q r).card : ℝ)^2 ≤ (Fintype.card ι : ℝ)^2*C := by
  classical
  let T := (Finset.univ : Finset Γ).filter (fun z => 0<(cells q z).card)
  let a := fun z : Γ => ((cells q z).card : ℝ)
  have hT (z : Γ) : z∈T ↔ 0<(cells q z).card := by simp [T]
  have inColour (j : ι) : 0<(cells q (q r j)).card :=
    Finset.card_pos.mpr ⟨(r,j),by simp [cells]⟩
  have row : ((rowLine q r).card : ℝ) = ∑ j, (a (q r j)-1) := by
    have h := congrArg (fun n : Nat => (n:ℝ)) (row_count q r hr hc)
    rw [Nat.cast_sum] at h
    rw [h]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Nat.cast_sub (Nat.succ_le_of_lt (inColour j)),Nat.cast_one,a]
  have energy : (∑ z ∈ T, a z*(a z-1)) = ∑ j, ((colLine q j).card : ℝ) := by
    have e := congrArg (fun n : Nat => (n:ℝ)) (colour_energy q hr hc)
    rw [Nat.cast_sum,Nat.cast_sum] at e
    rw [←e,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro z _
    by_cases zpos : 0<(cells q z).card
    · rw [if_pos zpos,Nat.cast_mul,Nat.cast_sub (Nat.succ_le_of_lt zpos),Nat.cast_one]
    · have hz : (cells q z).card=0 := by omega
      simp [a,zpos,hz]
  exact row_load_of_exact_counts q r a T C (fun j => (hT _).mpr (inColour j))
    (hr r) (fun z hz => by dsimp [a]; exact_mod_cast (Nat.succ_le_of_lt ((hT z).mp hz)))
    row energy col

private theorem nat_div_upper {a b : Nat} (hb : 0<b) :
    ((a/b:Nat):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  have H : (0:ℝ)<b := by exact_mod_cast hb
  apply (le_div_iff₀ H).mpr
  exact_mod_cast (Nat.div_mul_le_self a b)

/-- A normal board with the certified linear column bound has an actual
rainbow permutation, not a conditional lopsided/probability premise. -/
theorem rainbow_of_linear_column_bound (q : ι → ι → Γ)
    (hk : 16000≤Fintype.card ι)
    (hr : ∀ i, Function.Injective (q i))
    (hc : ∀ j, Function.Injective (fun i => q i j))
    (col : ∀ j, ((colLine q j).card : ℝ) ≤
      (351:ℝ)/10000 * ((Fintype.card ι * (Fintype.card ι-1) : Nat):ℝ)) :
    ∃ σ : Equiv.Perm ι, Function.Injective (fun i => q i (σ i)) := by
  let k := Fintype.card ι
  let N := k*(k-1)
  let R := 1874*N/10000
  let C := 351*N/10000
  have kn : 16000≤k := hk
  have nLarge : 255984000≤N := Nat.le_trans (by decide : 255984000≤16000*15999)
    (Nat.mul_le_mul kn (by omega))
  have kLarge : (16000:ℝ)≤(k:ℝ) := by exact_mod_cast kn
  have nLargeR : (255984000:ℝ)≤(N:ℝ) := by exact_mod_cast nLarge
  have npos : (0:ℝ)<N := by linarith
  have nonnegR : (0:ℝ)≤N := le_of_lt npos
  have hN : (N:ℝ)=(k:ℝ)*((k:ℝ)-1) := by
    dsimp [N]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  have rcomp (i : ι) : ((rowLine q i).card:ℝ) ≤ (1874:ℝ)/10000*(N:ℝ) := by
    have hrow := row_square q i ((351:ℝ)/10000*(N:ℝ)) hr hc col
    have ha : (351:ℝ)/10000*(k:ℝ) ≤ ((1874:ℝ)/10000)^2*((k:ℝ)-1) := by
      linarith
    have hkN : 0≤(k:ℝ)*(N:ℝ) := mul_nonneg (Nat.cast_nonneg _) nonnegR
    have hcomparison : (k:ℝ)^2*((351:ℝ)/10000*(N:ℝ)) ≤
        ((1874:ℝ)/10000*(N:ℝ))^2 := by
      calc
        _ = ((k:ℝ)*(N:ℝ))*((351:ℝ)/10000*(k:ℝ)) := by ring
        _ ≤ ((k:ℝ)*(N:ℝ))*(((1874:ℝ)/10000)^2*((k:ℝ)-1)) :=
          mul_le_mul_of_nonneg_left ha hkN
        _ = _ := by rw [hN]; ring
    nlinarith [hrow.trans hcomparison, Nat.cast_nonneg (α:=ℝ) (rowLine q i).card]
  have hR2 : ∀ i, (rowLine q i).card≤R := by
    intro i
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    have h : ((rowLine q i).card:ℝ)*10000 ≤ 1874*(N:ℝ) := by linarith [rcomp i]
    exact_mod_cast h
  have hC2 : ∀ i, (colLine q i).card≤C := by
    intro i
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    have h : ((colLine q i).card:ℝ)*10000 ≤ 351*(N:ℝ) := by linarith [col i]
    exact_mod_cast h
  have rupper : (R:ℝ) ≤ (1874:ℝ)/10000*(N:ℝ) := by
    exact (nat_div_upper (a:=1874*N) (by decide : 0<10000)).trans_eq (by push_cast; ring)
  have cupper : (C:ℝ) ≤ (351:ℝ)/10000*(N:ℝ) := by
    exact (nat_div_upper (a:=351*N) (by decide : 0<10000)).trans_eq (by push_cast; ring)
  let μ : ℝ := 4/(N:ℝ)
  have μpos : 0≤μ := by dsimp [μ]; positivity
  apply rainbow_of_line_loads q R C μ μpos hR2 hC2
  have ha : 1+μ ≤ (1+(4:ℝ)/255984000) := by
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) (by norm_num) nLargeR)
  have hr' : 1+(R:ℝ)*μ ≤ 1+4*(1874:ℝ)/10000 := by
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right rupper μpos).trans_eq ?_)
    dsimp [μ]
    field_simp [ne_of_gt npos]
    <;> ring
  have hc' : 1+(C:ℝ)*μ ≤ 1+4*(351:ℝ)/10000 := by
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_right cupper μpos).trans_eq ?_)
    dsimp [μ]
    field_simp [ne_of_gt npos]
    <;> ring
  have hproduct : (1+μ)*(1+(R:ℝ)*μ)^2*(1+(C:ℝ)*μ)^2 ≤
      (1+(4:ℝ)/255984000)*(1+4*(1874:ℝ)/10000)^2*(1+4*(351:ℝ)/10000)^2 := by
    gcongr
  have endpoint : (1+(4:ℝ)/255984000)*(1+4*(1874:ℝ)/10000)^2*(1+4*(351:ℝ)/10000)^2≤4 := by
    norm_num
  have h4 := hproduct.trans endpoint
  change (1/(N:ℝ))*(1+μ)*(1+(R:ℝ)*μ)^2*(1+(C:ℝ)*μ)^2≤μ
  calc
    _ = (1/(N:ℝ))*((1+μ)*(1+(R:ℝ)*μ)^2*(1+(C:ℝ)*μ)^2) := by ring
    _ ≤ (1/(N:ℝ))*4 := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = μ := by dsimp [μ]; ring

#print axioms rainbow_of_linear_column_bound

end DensePrime.LinearBoardBound
