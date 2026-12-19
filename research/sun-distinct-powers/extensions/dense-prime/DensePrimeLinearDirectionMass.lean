import DensePrimeLinearDirectionCutoff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators

/-! Finite mass of all short primitive signed directions. Positive first
coordinate and nonzero second coordinate are represented by the magnitudes
plus a sign. All 112 rows are checked by the ordinary kernel decider. -/
namespace DensePrime.LinearDirectionMass

open DensePrime.LinearDirectionCutoff

abbrev Code := Fin 112 × Fin 112 × Bool

def height (u : Code) : Nat := max (u.1.val+1) (u.2.1.val+1)
def primitive (u : Code) : Prop := (u.1.val+1).Coprime (u.2.1.val+1)
instance (u : Code) : Decidable (primitive u) := by unfold primitive; infer_instance

def weight (u : Code) : Nat := if primitive u then tick (height u) else 0

private def row (a : Fin 112) : Nat :=
  ∑ b : Fin 112, if (a.val+1).Coprime (b.val+1) then tick (max (a.val+1) (b.val+1)) else 0

private def rowTable (a : Fin 112) : Nat :=
  (![430958,199912,240297,166579,248262,98247,237527,132294,168512,97293,211180,74872,
    199112,89732,107982,97735,177897,61296,168592,69366,96394,74543,151998,51684,
    120674,67970,95443,59871,131126,35319,124960,63106,74775,56648,80555,38150,
    108486,51721,65609,41586,98788,28229,94230,42923,49170,43092,85727,28561,
    71631,32655,50023,35892,74185,24625,52485,30113,43314,32273,63798,16873,
    60581,29102,33452,28446,40966,16272,51407,23948,31591,16374,45740,15030,
    42991,20710,21907,18813,30015,11373,35249,13854,22222,15720,30400,8464,
    21550,13384,16937,11397,23560,6083,17206,9922,12649,9033,13233,5445,
    15059,6129,8095,4931,11159,3241,9149,3863,3406,3167,5423,1509,
    3613,1016,1160,384] : Fin 112 → Nat) a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 55000000 in
private theorem row_correct (a : Fin 112) : row a = rowTable a := by
  fin_cases a <;> decide

set_option maxRecDepth 4096 in
private theorem row_total : (∑ a : Fin 112, rowTable a)=6773180 := by decide

/-- Exact rounded integer ticks for the whole signed primitive domain. -/
theorem total_ticks : (∑ u : Code, weight u)=13546360 := by
  have h (a : Fin 112) :
      (∑ t : Fin 112 × Bool, weight (a,t)) = 2*row a := by
    rw [Fintype.sum_prod_type]
    unfold row
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp [weight,height,primitive,Fintype.sum_bool,two_mul]
  rw [Fintype.sum_prod_type]
  simp_rw [h,row_correct]
  rw [← Finset.mul_sum,row_total]
  decide

/-- A subset of short directions, injected into sign–magnitude codes,
has no more than 136 units of surplus over the 1/113-tail cutoff. -/
theorem short_mass_le {α : Type*} [DecidableEq α]
    (P : Finset α) (code : α → Code)
    (hinj : Set.InjOn code (P : Set α))
    (hprim : ∀ u∈P, primitive (code u)) :
    (∑ u∈P, surplus (height (code u))) ≤ (136:ℚ) := by
  classical
  have hb (u : Code) : 0<height u ∧ height u≤113 := by
    have ha := u.1.isLt
    have hb := u.2.1.isLt
    exact ⟨lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _),
      max_le (by omega) (by omega)⟩
  have hsum :
      (∑ u∈P, weight (code u)) ≤ ∑ u : Code, weight u := by
    rw [← Finset.sum_image (fun a ha b hb e => hinj ha hb e)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hnum : (∑ u∈P, weight (code u)) ≤ 13600000 := by
    rw [total_ticks] at hsum
    omega
  calc
    _ ≤ ∑ u∈P, (weight (code u):ℚ)/100000 := by
      apply Finset.sum_le_sum
      intro u hu
      rw [weight,if_pos (hprim u hu)]
      exact tick_upper (hb _).1 (hb _).2
    _ = ((∑ u∈P, weight (code u):Nat):ℚ)/100000 := by
      push_cast
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ 136 := by
      apply (div_le_iff₀ (by decide : (0:ℚ)<100000)).mpr
      norm_num
      exact_mod_cast hnum

#print axioms total_ticks
#print axioms short_mass_le

end DensePrime.LinearDirectionMass
