import DensePrimeDirectionCutoff
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open scoped BigOperators

/-! Finite mass of all short primitive signed directions. Positive first
coordinate and nonzero second coordinate are represented by the magnitudes
plus a sign. All 57 rows are checked by the ordinary kernel decider. -/
namespace DensePrime.DirectionMass

open DensePrime.DirectionCutoff

abbrev Code := Fin 57 × Fin 57 × Bool

def height (u : Code) : Nat := max (u.1.val+1) (u.2.1.val+1)
def primitive (u : Code) : Prop := (u.1.val+1).Coprime (u.2.1.val+1)
instance (u : Code) : Decidable (primitive u) := by unfold primitive; infer_instance

def weight (u : Code) : Nat := if primitive u then tick (height u) else 0

private def row (a : Fin 57) : Nat :=
  ∑ b : Fin 57, if (a.val+1).Coprime (b.val+1) then tick (max (a.val+1) (b.val+1)) else 0

private def rowTable (a : Fin 57) : Nat :=
  (![364651,166557,195810,133223,194880,76019,180329,98937,124022,70603,
    150523,52644,137513,61135,72380,64375,115089,39068,105409,42672,
    58263,44248,88146,29456,67279,37166,50963,31275,66773,17562,
    60421,29739,34343,25267,34835,15923,43512,20216,24569,14885,
    33629,9148,29054,12631,13571,11147,20452,6335,14443,5951,
    8103,5065,8792,2399,3893,1519,1116] : Fin 57 → Nat) a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
private theorem row_correct (a : Fin 57) : row a = rowTable a := by
  fin_cases a <;> decide

set_option maxRecDepth 4096 in
private theorem row_total : (∑ a : Fin 57, rowTable a)=3427928 := by decide

/-- Exact rounded integer ticks for the whole signed primitive domain. -/
theorem total_ticks : (∑ u : Code, weight u)=6855856 := by
  have h (a : Fin 57) :
      (∑ t : Fin 57 × Bool, weight (a,t)) = 2*row a := by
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
has no more than 69 units of surplus over the 1/58-tail cutoff. -/
theorem short_mass_le {α : Type*} [DecidableEq α]
    (P : Finset α) (code : α → Code)
    (hinj : Set.InjOn code (P : Set α))
    (hprim : ∀ u∈P, primitive (code u)) :
    (∑ u∈P, surplus (height (code u))) ≤ (69:ℚ) := by
  classical
  have hb (u : Code) : 0<height u ∧ height u≤58 := by
    have ha := u.1.isLt
    have hb := u.2.1.isLt
    exact ⟨lt_of_lt_of_le (Nat.succ_pos _) (le_max_left _ _),
      max_le (by omega) (by omega)⟩
  have hsum :
      (∑ u∈P, weight (code u)) ≤ ∑ u : Code, weight u := by
    rw [← Finset.sum_image (fun a ha b hb e => hinj ha hb e)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hnum : (∑ u∈P, weight (code u)) ≤ 6900000 := by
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
    _ ≤ 69 := by
      apply (div_le_iff₀ (by decide : (0:ℚ)<100000)).mpr
      norm_num
      exact_mod_cast hnum

#print axioms total_ticks
#print axioms short_mass_le

end DensePrime.DirectionMass
