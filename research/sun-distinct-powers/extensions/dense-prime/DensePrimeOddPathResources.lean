import DensePrimeOddPathWiring
import DensePrimeLiftRealization

/-! Row and column incidence capacities for the odd-base lift. -/
namespace DensePrime.OddPathResources

open DensePrime.OddPathWiring DensePrime.LiftRealization
open scoped BigOperators

def highAllowed (c endpoint : Nat) (atC atEnd : Bool) (j : Nat) (b : Bool) : Prop :=
  if j = c then b = !atC else if j = endpoint then b = !atEnd else True

def demand (c endpoint : Nat) (atC atEnd : Bool) (j : Nat) : ZMod 2 :=
  if j = c then bitVal (!atC) else if j = endpoint then bitVal (!atEnd) else 1

abbrev rowDemand (h c : Nat) := demand c (h-1)
abbrev colDemand (c : Nat) := demand c 0

private theorem bitVal_inj : Function.Injective bitVal := by
  intro a b h
  cases a <;> cases b
  all_goals first
    | rfl
    | exact False.elim ((by decide : ¬ ((0 : ZMod 2) = 1)) h)
    | exact False.elim ((by decide : ¬ ((1 : ZMod 2) = 0)) h)

private theorem slot_one {ι : Type*} [Fintype ι] (u : ι → Nat) (b : ι → Bool)
    {j : Nat} (a : ι) (ha : u a = j) (only : ∀ k, u k = j → k = a) :
    (∑ k, if u k = j then bitVal (b k) else 0) = bitVal (b a) := by
  classical
  rw [Finset.sum_eq_single a]
  · simp [ha]
  · intro k _ hne
    exact if_neg (fun hk => hne (only k hk))
  · simp

private theorem slot_two {ι : Type*} [Fintype ι] (u : ι → Nat) (b : ι → Bool)
    {j : Nat} (a d : ι) (had : a ≠ d) (ha : u a = j) (hd : u d = j)
    (only : ∀ k, u k = j → k = a ∨ k = d) :
    (∑ k, if u k = j then bitVal (b k) else 0) = bitVal (b a) + bitVal (b d) := by
  classical
  calc
    _ = ∑ k : ι, ((if k = a then bitVal (b a) else 0) +
        (if k = d then bitVal (b d) else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hka : k = a
      · subst k
        simp [ha, had]
      by_cases hkd : k = d
      · subst k
        simp [hd, had.symm]
      · have hn : u k ≠ j := fun hk => (only k hk).elim hka hkd
        simp [hn, hka, hkd]
    _ = _ := by rw [Finset.sum_add_distrib]; simp

/-- The common row/column proof: the diagonal uses every index except c;
the path uses every index except one endpoint. The parity equation makes
the two bits opposite at exactly the other indices. -/
theorem side_profiles {h c endpoint : Nat} (hn : c ≠ endpoint)
    (step : Step h → Fin h) (hstep : Function.Injective step)
    (hrange : ∀ j : Fin h, (∃ i, step i = j) ↔ j.val ≠ endpoint)
    (atC atEnd : Bool) (b : Triangle h c → Bool)
    (hs : ∀ j : Fin h,
      (∑ k : Triangle h c,
        if (Sum.elim (fun a : Diag h c => a.val) step k) = j then bitVal (b k) else 0) =
          demand c endpoint atC atEnd j.val) :
    ∀ j : Nat, j < h → Profile (fun k : Triangle h c =>
      (Sum.elim (fun a : Diag h c => a.val) step k).val) b (highAllowed c endpoint atC atEnd) j := by
  classical
  intro j hj
  let J : Fin h := ⟨j,hj⟩
  let u : Triangle h c → Nat := fun k =>
    (Sum.elim (fun a : Diag h c => a.val) step k).val
  have hs' : (∑ k, if u k = j then bitVal (b k) else 0) =
        demand c endpoint atC atEnd j := by
    simpa only [u, J, Fin.ext_iff] using hs J
  have diag_unique (k : Diag h c) (hk : u (.inl k) = j) (hjc : j ≠ c) :
      k = ⟨J,hjc⟩ := Subtype.ext (Fin.ext hk)
  have step_unique (k i : Step h) (hi : step i = J) (hk : u (.inr k) = j) :
      k = i := hstep ((Fin.ext hk).trans hi.symm)
  by_cases hjc : j = c
  · have hjend : j ≠ endpoint := by simpa only [hjc] using hn
    obtain ⟨i, hi⟩ := (hrange J).mpr hjend
    have hia : u (.inr i) = j := congrArg Fin.val hi
    have only (k : Triangle h c) (hk : u k = j) : k = .inr i := by
      cases k with
      | inl a => exact (a.property (hk.trans hjc)).elim
      | inr k => exact congrArg Sum.inr (step_unique k i hi hk)
    have hbit : b (.inr i) = !atC := bitVal_inj (by
      rw [slot_one u b (.inr i) hia only, demand, if_pos hjc] at hs'
      exact hs')
    exact .single (.inr i) hia only (fun x => by simp [highAllowed, hjc, hbit])
  · let d : Diag h c := ⟨J,hjc⟩
    have hda : u (.inl d) = j := rfl
    by_cases hjend : j = endpoint
    · have only (k : Triangle h c) (hk : u k = j) : k = .inl d := by
        cases k with
        | inl a => exact congrArg Sum.inl (diag_unique a hk hjc)
        | inr k =>
          exact (((hrange J).mp ⟨k,Fin.ext hk⟩) hjend).elim
      have hbit : b (.inl d) = !atEnd := bitVal_inj (by
        rw [slot_one u b (.inl d) hda only, demand, if_neg hjc, if_pos hjend] at hs'
        exact hs')
      exact .single (.inl d) hda only (fun x => by simp [highAllowed, hjc, hjend, hn.symm, hbit])
    · obtain ⟨i, hi⟩ := (hrange J).mpr hjend
      have hia : u (.inr i) = j := congrArg Fin.val hi
      have only (k : Triangle h c) (hk : u k = j) : k = .inl d ∨ k = .inr i := by
        cases k with
        | inl a => exact Or.inl (congrArg Sum.inl (diag_unique a hk hjc))
        | inr k => exact Or.inr (congrArg Sum.inr (step_unique k i hi hk))
      have hbit := hs'
      rw [slot_two u b (.inl d) (.inr i) (by simp) hda hia only,
        demand, if_neg hjc, if_neg hjend] at hbit
      exact .double (.inl d) (.inr i) hda hia only hbit
        (fun x => by simp [highAllowed, hjc, hjend])

theorem initial_range {h : Nat} (j : Fin h) :
    (∃ i : Step h, initial i = j) ↔ j.val ≠ h-1 := by
  have hj := j.isLt
  constructor
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    have hb := i.isLt
    change i.val = j.val at hv
    omega
  · intro hne
    exact ⟨⟨j.val, by omega⟩,Fin.ext rfl⟩

theorem terminal_range {h : Nat} (j : Fin h) :
    (∃ i : Step h, terminal i = j) ↔ j.val ≠ 0 := by
  have hj := j.isLt
  constructor
  · rintro ⟨i, hi⟩
    have hv := congrArg Fin.val hi
    change i.val+1 = j.val at hv
    omega
  · intro hne
    exact ⟨⟨j.val-1, by omega⟩,Fin.ext (by change j.val-1+1=j.val; omega)⟩

private theorem slot_reduce {h c : Nat} (b : Triangle h c × Fin 3 → Bool) (j : Fin h) :
    ((∑ e, if resource e = some (row (c := c) j) then bitVal (b e) else 0) =
        ∑ k : Triangle h c, if ri k = j then bitVal (b (k,0)) else 0) ∧
    ((∑ e, if resource e = some (col (c := c) j) then bitVal (b e) else 0) =
        ∑ k : Triangle h c, if ci k = j then bitVal (b (k,1)) else 0) := by
  classical
  constructor <;> rw [Fintype.sum_prod_type] <;> apply Finset.sum_congr rfl <;>
    intro k _
  all_goals
    by_cases hz : (zi k).val ≠ c ∧ (zi k).val ≠ miss h
    <;> simp [Fin.sum_univ_succ, resource, row, col, colour, hz]

private theorem ri_eq_elim {h c : Nat} :
    (ri : Triangle h c → Fin h) = Sum.elim (fun a : Diag h c => a.val) initial := by
  funext k
  cases k <;> rfl

private theorem ci_eq_elim {h c : Nat} :
    (ci : Triangle h c → Fin h) = Sum.elim (fun a : Diag h c => a.val) terminal := by
  funext k
  cases k <;> rfl

theorem row_profiles {h c : Nat} (hc : c ≠ h-1) (r0 ra : Bool)
    (b : Triangle h c × Fin 3 → Bool)
    (hs : ∀ j : Fin h, (∑ e, if resource e = some (row (c := c) j)
      then bitVal (b e) else 0) = rowDemand h c r0 ra j.val) :
    ∀ j : Nat, j<h → Profile (fun k : Triangle h c => (ri k).val)
      (fun k => b (k,0)) (highAllowed c (h-1) r0 ra) j := by
  have hinj : Function.Injective (initial (h := h)) := by
    intro i k he
    have hv := congrArg (fun x : Fin h => x.val) he
    exact Fin.ext hv
  rw [ri_eq_elim]
  apply side_profiles hc initial hinj initial_range r0 ra
  intro j
  rw [← ri_eq_elim]
  exact (slot_reduce b j).1.symm.trans (hs j)

theorem col_profiles {h c : Nat} (hc : c ≠ 0) (c0 cb : Bool)
    (b : Triangle h c × Fin 3 → Bool)
    (hs : ∀ j : Fin h, (∑ e, if resource e = some (col (c := c) j)
      then bitVal (b e) else 0) = colDemand c c0 cb j.val) :
    ∀ j : Nat, j<h → Profile (fun k : Triangle h c => (ci k).val)
      (fun k => b (k,1)) (highAllowed c 0 c0 cb) j := by
  have hinj : Function.Injective (terminal (h := h)) := by
    intro i k he
    have hv := congrArg Fin.val he
    change i.val+1=k.val+1 at hv
    exact Fin.ext (by omega)
  rw [ci_eq_elim]
  apply side_profiles hc terminal hinj terminal_range c0 cb
  intro j
  rw [← ci_eq_elim]
  exact (slot_reduce b j).2.symm.trans (hs j)

#print axioms side_profiles
#print axioms row_profiles
#print axioms col_profiles

end DensePrime.OddPathResources
