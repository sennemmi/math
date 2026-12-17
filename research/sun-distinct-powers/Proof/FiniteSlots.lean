import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace SunDistinctPowers.FiniteSlots
open scoped BigOperators

/-- Flatten finitely many fibres of specified sizes into consecutive
integer slots, in the order of their fibre labels. -/
theorem consecutive_sigma (k : ℕ) (width : Fin k → ℕ) :
    ∃ E : (Σ c, Fin (width c)) ≃ Fin (∑ c, width c),
      ∀ c, ∃ r : ℕ, ∀ i : Fin (width c), (E ⟨c,i⟩).val=r+i.val := by
  induction k with
  | zero =>
    letI : IsEmpty (Fin (∑ c, width c)) := by
      rw [show (∑ c, width c)=0 by simp]
      infer_instance
    refine ⟨Equiv.equivOfIsEmpty _ _,?_⟩
    intro c
    exact Fin.elim0 c
  | succ k ih =>
    let W := fun c : Fin k => width c.succ
    obtain ⟨F,hF⟩ := ih W
    let A := (Σ c : Fin (k+1), Fin (width c))
    let B := Fin (width 0) ⊕ (Σ c : Fin k, Fin (W c))
    let split : A ≃ B :=
      { toFun := fun ⟨c,i⟩ =>
          (Fin.cases (motive:=fun c => Fin (width c) → B)
            (fun i => .inl i) (fun c i => .inr ⟨c,i⟩) c) i
        invFun := fun b => b.elim (fun i => ⟨0,i⟩) (fun ⟨c,i⟩ => ⟨c.succ,i⟩)
        left_inv := by rintro ⟨c,i⟩; cases c using Fin.cases <;> rfl
        right_inv := by rintro (i|⟨c,i⟩) <;> rfl }
    have hsum : width 0 + (∑ c, W c) = ∑ c, width c := (Fin.sum_univ_succ width).symm
    let E : A ≃ Fin (∑ c, width c) := split.trans
      ((Equiv.sumCongr (Equiv.refl _) F).trans (finSumFinEquiv.trans (finCongr hsum)))
    refine ⟨E,?_⟩
    intro c
    cases c using Fin.cases with
    | zero =>
      refine ⟨0,fun i => ?_⟩
      change (finSumFinEquiv (.inl i) : Fin (width 0 + ∑ c, W c)).val = 0+i.val
      rw [finSumFinEquiv_apply_left]
      simp
    | succ c =>
      obtain ⟨r,hr⟩ := hF c
      refine ⟨width 0+r,?_⟩
      intro i
      change ((finCongr hsum) (finSumFinEquiv (.inr (F ⟨c,i⟩)))).val = width 0+r+i.val
      rw [finCongr_apply_coe,finSumFinEquiv_apply_right]
      change width 0+(F ⟨c,i⟩).val = width 0+r+i.val
      rw [hr i,Nat.add_assoc]

#print axioms consecutive_sigma
end SunDistinctPowers.FiniteSlots

namespace SunDistinctPowers.FiniteSlots

/-- Reflect the second row while flattening two rows of length s, so
the resulting two slots in a class are complementary. -/
def mirrorRow (s : ℕ) : Fin 2 × Fin s ≃ Fin 2 × Fin s where
  toFun z := (z.1, if z.1.val=0 then z.2 else z.2.rev)
  invFun z := (z.1, if z.1.val=0 then z.2 else z.2.rev)
  left_inv z := by rcases z with ⟨i,j⟩; by_cases h:i.val=0 <;> simp [h]
  right_inv z := by rcases z with ⟨i,j⟩; by_cases h:i.val=0 <;> simp [h]

/-- Zero-based slots for the s size-two fibres. -/
def complementarySlots (s : ℕ) : Fin s × Fin 2 ≃ Fin (2*s) :=
  (Equiv.prodComm _ _).trans ((mirrorRow s).trans finProdFinEquiv)

theorem complementarySlots_first {s : ℕ} (j : Fin s) :
    (complementarySlots s (j,0)).val = j.val := by
  change (if (0 : Fin 2).val=0 then j else j.rev).val + s*(0 : Fin 2).val = j.val
  simp

theorem complementarySlots_second {s : ℕ} (j : Fin s) :
    (complementarySlots s (j,1)).val = 2*s-1-j.val := by
  change (if (1 : Fin 2).val=0 then j else j.rev).val + s*(1 : Fin 2).val = _
  simp only [Fin.val_one, one_ne_zero, if_false, Nat.mul_one]
  have h := j.isLt
  simp only [Fin.val_rev]
  omega

#print axioms complementarySlots_first
#print axioms complementarySlots_second
end SunDistinctPowers.FiniteSlots

namespace SunDistinctPowers.FiniteSlots
open scoped BigOperators

/-- Layout of the two size ranges. The first summand represents s
two-element fibres, while the second has arbitrary successive widths. -/
theorem split_layout (s k : ℕ) (width : Fin k → ℕ) :
    ∃ E : (Fin s × Fin 2) ⊕ (Σ c, Fin (width c)) ≃ Fin (2*s+∑ c,width c),
      (∀ c : Fin s, (E (.inl (c,0))).val = c.val ∧
        (E (.inl (c,1))).val = 2*s-1-c.val) ∧
      (∀ c : Fin k, ∃ r : ℕ, ∀ i : Fin (width c), (E (.inr ⟨c,i⟩)).val=r+i.val) := by
  obtain ⟨F,hF⟩ := consecutive_sigma k width
  let E := (Equiv.sumCongr (complementarySlots s) F).trans finSumFinEquiv
  refine ⟨E, ?_,?_⟩
  · intro c
    constructor
    · change (finSumFinEquiv (.inl (complementarySlots s (c,0)))).val=c.val
      simpa [finSumFinEquiv_apply_left] using complementarySlots_first c
    · change (finSumFinEquiv (.inl (complementarySlots s (c,1)))).val=2*s-1-c.val
      simpa [finSumFinEquiv_apply_left] using complementarySlots_second c
  · intro c
    obtain ⟨r,hr⟩ := hF c
    refine ⟨2*s+r,fun i => ?_⟩
    change (finSumFinEquiv (.inr (F ⟨c,i⟩))).val = 2*s+r+i.val
    rw [finSumFinEquiv_apply_right]
    change 2*s+(F ⟨c,i⟩).val=2*s+r+i.val
    rw [hr i,Nat.add_assoc]

#print axioms split_layout
end SunDistinctPowers.FiniteSlots

namespace SunDistinctPowers.FiniteSlots
open scoped BigOperators

/-- Place all two-element classes at complementary prefix positions and
all other classes in consecutive blocks. Indices are zero-based. -/
theorem finite_class_layout {K : Type*} [Fintype K] (width : K → ℕ) :
    ∃ E : (Σ c, Fin (width c)) ≃ Fin (∑ c, width c),
      (∀ c (hc : width c=2), ∃ p q : ℕ, p<q ∧ p+q+2≤(∑ c, width c)+1 ∧
        ∀ i : Fin (width c), (E ⟨c,i⟩).val=if i.val=0 then p else q) ∧
      (∀ c, width c≠2 → ∃ r : ℕ, ∀ i : Fin (width c), (E ⟨c,i⟩).val=r+i.val) := by
  classical
  let P := {c : K // width c=2}
  let T := {c : K // width c≠2}
  let s := Fintype.card P
  let t := Fintype.card T
  let ep : Fin s ≃ P := (Fintype.equivFin P).symm
  let et : Fin t ≃ T := (Fintype.equivFin T).symm
  let W : Fin t → ℕ := fun i => width (et i).val
  let split : (Σ c, Fin (width c)) ≃
      (Σ c : P, Fin (width c.val)) ⊕ (Σ c : T, Fin (width c.val)) :=
    { toFun := fun x => if h : width x.1=2 then .inl ⟨⟨x.1,h⟩,x.2⟩
        else .inr ⟨⟨x.1,h⟩,x.2⟩
      invFun := fun z => z.elim (fun ⟨c,i⟩ => ⟨c.val,i⟩) (fun ⟨c,i⟩ => ⟨c.val,i⟩)
      left_inv := by rintro ⟨c,i⟩; by_cases h:width c=2 <;> simp [h]
      right_inv := by
        rintro (⟨c,i⟩|⟨c,i⟩)
        · simp [c.property] <;> rfl
        · simp [c.property] <;> rfl }
  let pE : (Σ c : P, Fin (width c.val)) ≃ Fin s × Fin 2 :=
    (Equiv.sigmaCongr ep.symm (fun c : P => finCongr c.property)).trans (Equiv.sigmaEquivProd _ _)
  let tE : (Σ c : T, Fin (width c.val)) ≃ (Σ c, Fin (W c)) :=
    Equiv.sigmaCongr et.symm (fun c : T => finCongr (by
      change width c.val = width (et (et.symm c)).val
      rw [Equiv.apply_symm_apply]))
  obtain ⟨L,hP,hT⟩ := split_layout s t W
  let E' := split.trans ((Equiv.sumCongr pE tE).trans L)
  have hcard : 2*s + (∑ c, W c) = ∑ c, width c := by
    simpa only [Fintype.card_fin,Fintype.card_sigma] using (Fintype.card_congr E').symm
  let E := E'.trans (finCongr hcard)
  refine ⟨E,?_,?_⟩
  · intro c hc
    let j : Fin s := ep.symm ⟨c,hc⟩
    have hj := j.isLt
    refine ⟨j.val,2*s-1-j.val,by omega,by omega,?_⟩
    intro i
    have hsplit : split ⟨c,i⟩ = .inl ⟨⟨c,hc⟩,i⟩ := by simp [split,hc]
    have hpE : (pE ⟨⟨c,hc⟩,i⟩).1 = j := rfl
    have hpE' : (pE ⟨⟨c,hc⟩,i⟩).2.val=i.val := rfl
    change (L ((Equiv.sumCongr pE tE) (split ⟨c,i⟩))).val = _
    rw [hsplit]
    change (L (.inl (pE ⟨⟨c,hc⟩,i⟩))).val = _
    have hprod : pE ⟨⟨c,hc⟩,i⟩ = (j,(pE ⟨⟨c,hc⟩,i⟩).2) := Prod.ext hpE rfl
    rw [hprod]
    by_cases hi : i.val=0
    · have hh : (pE ⟨⟨c,hc⟩,i⟩).2=0 := Fin.ext (hpE'.trans hi)
      rw [hh,if_pos hi]
      exact (hP j).1
    · have hv := i.isLt
      have h1 : i.val=1 := by omega
      have hh : (pE ⟨⟨c,hc⟩,i⟩).2=1 := Fin.ext (hpE'.trans h1)
      rw [hh,if_neg hi]
      exact (hP j).2
  · intro c hc
    let j : Fin t := et.symm ⟨c,hc⟩
    obtain ⟨r,hr⟩ := hT j
    refine ⟨r,?_⟩
    intro i
    have hsplit : split ⟨c,i⟩ = .inr ⟨⟨c,hc⟩,i⟩ := by simp [split,hc]
    change (L ((Equiv.sumCongr pE tE) (split ⟨c,i⟩))).val = _
    rw [hsplit]
    change (L (.inr (tE ⟨⟨c,hc⟩,i⟩))).val = _
    exact hr (tE ⟨⟨c,hc⟩,i⟩).2

#print axioms finite_class_layout
end SunDistinctPowers.FiniteSlots


