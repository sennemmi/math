import Mathlib

namespace SunDistinctPowers.EightLocal
open Function
open scoped BigOperators

abbrev CollisionEvent (n : ℕ) := Fin n × Fin n × Fin n × Fin n

def collisionEvents {n : ℕ} {R : Type*} [DecidableEq R] (M : Fin n → Fin n → R) :
    Finset (CollisionEvent n) := Finset.univ.filter fun e =>
  e.1 ≠ e.2.1 ∧ e.2.2.1 < e.2.2.2 ∧ M e.1 e.2.2.1 = M e.2.1 e.2.2.2

private def attached {n : ℕ} (e : CollisionEvent n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun s => s e.1 = e.2.2.1 ∧ s e.2.1 = e.2.2.2)

private theorem normalizer {n : ℕ} (i j : Fin (n+2)) (hij : i ≠ j) :
    ∃ s : Equiv.Perm (Fin (n+2)), s 0 = i ∧ s 1 = j := by
  let π := Equiv.swap 0 i
  have h0 : π 0 = i := Equiv.swap_apply_left _ _
  have h1 : π 1 ≠ i := by
    intro h
    have hne : (1 : Fin (n+2)) ≠ 0 := by simpa using (show (1 : ℕ) ≠ 0 by decide)
    exact hne (π.injective (h.trans h0.symm))
  refine ⟨π.trans (Equiv.swap (π 1) j),?_,?_⟩
  · change Equiv.swap (π 1) j (π 0) = i
    rw [h0, Equiv.swap_apply_of_ne_of_ne h1.symm hij]
  · exact Equiv.swap_apply_left _ _

private theorem fixed_fibre {n : ℕ} :
    (attached ((0,1,0,1) : CollisionEvent (n+2))).card ≤ n.factorial := by
  let E : Equiv.Perm (Fin (n+2)) ≃ _ := Equiv.Perm.decomposeFin
  let F : Equiv.Perm (Fin (n+1)) ≃ _ := Equiv.Perm.decomposeFin
  let code (s : Equiv.Perm (Fin (n+2))) := (F (E s).2).2
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  rw [← hcard]
  apply Finset.card_le_card_of_injOn code
  · intro s _
    exact Finset.mem_univ _
  · intro s hs t ht he
    have zero (p : Equiv.Perm (Fin (n+2))) : p 0 = (E p).1 := by
      have hh := congrArg (fun q : Equiv.Perm (Fin (n+2)) => q 0) (E.symm_apply_apply p)
      rw [← hh]
      exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
    have one (p : Equiv.Perm (Fin (n+2))) (h0 : (E p).1 = 0) :
        p 1 = ((E p).2 0).succ := by
      have hh := congrArg (fun q : Equiv.Perm (Fin (n+2)) => q 1) (E.symm_apply_apply p)
      rw [← hh]
      change Equiv.Perm.decomposeFin.symm ((E p).1,(E p).2) 1 = _
      rw [Equiv.Perm.decomposeFin_symm_apply_one,h0]
      simp
    have fst (p : Equiv.Perm (Fin (n+1))) : p 0 = (F p).1 := by
      have hh := congrArg (fun q : Equiv.Perm (Fin (n+1)) => q 0) (F.symm_apply_apply p)
      rw [← hh]
      exact Equiv.Perm.decomposeFin_symm_apply_zero _ _
    have hs' := (Finset.mem_filter.mp hs).2
    have ht' := (Finset.mem_filter.mp ht).2
    have hs0 : (E s).1 = 0 := (zero s).symm.trans hs'.1
    have ht0 : (E t).1 = 0 := (zero t).symm.trans ht'.1
    have hs1 : (F (E s).2).1 = 0 := by
      rw [← fst]
      exact Fin.succ_injective _ ((one s hs0).symm.trans hs'.2)
    have ht1 : (F (E t).2).1 = 0 := by
      rw [← fst]
      exact Fin.succ_injective _ ((one t ht0).symm.trans ht'.2)
    apply E.injective
    apply Prod.ext (hs0.trans ht0.symm)
    apply F.injective
    exact Prod.ext (hs1.trans ht1.symm) he

private theorem event_fibre {n : ℕ} {e : CollisionEvent (n+2)}
    (hij : e.1 ≠ e.2.1) (hab : e.2.2.1 ≠ e.2.2.2) :
    (attached e).card ≤ n.factorial := by
  rcases e with ⟨i,j,a,b⟩
  obtain ⟨ρ,hρ0,hρ1⟩ := normalizer i j hij
  obtain ⟨τ,hτ0,hτ1⟩ := normalizer a b hab
  refine le_trans ?_ fixed_fibre
  let F (σ : Equiv.Perm (Fin (n+2))) := ρ.trans (σ.trans τ.symm)
  apply Finset.card_le_card_of_injOn F
  · intro σ hσ
    have he := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (τ.symm (σ (ρ 0)) = 0) ∧ (τ.symm (σ (ρ 1)) = 1)
    change σ i=a ∧ σ j=b at he
    rw [hρ0,hρ1,he.1,he.2,← hτ0,← hτ1]
    exact ⟨τ.symm_apply_apply _,τ.symm_apply_apply _⟩
  · intro σ _ υ _ he
    apply Equiv.ext
    intro k
    have hh := congrArg (fun f : Equiv.Perm (Fin (n+2)) => f (ρ.symm k)) he
    apply τ.symm.injective
    simpa only [F,Equiv.trans_apply,Equiv.apply_symm_apply] using hh

/-- Each ordered-column collision eliminates at most (m-2)! arrangements. -/
theorem matching_of_event_bound {n : ℕ} {R : Type*} [DecidableEq R]
    (M : Fin (n+2) → Fin (n+2) → R)
    (hE : (collisionEvents M).card < (n+2)*(n+1)) :
    ∃ s : Equiv.Perm (Fin (n+2)), Injective (fun i => M i (s i)) := by
  classical
  let E := collisionEvents M
  let bad := E.biUnion attached
  have hBnd : bad.card ≤ E.card*n.factorial := by
    calc
      bad.card ≤ ∑ e ∈ E, (attached e).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ E, n.factorial := by
        apply Finset.sum_le_sum
        intro e he
        have h := (Finset.mem_filter.mp he).2
        exact event_fibre h.1 h.2.1.ne
      _ = _ := by simp
  by_contra! h
  have hAll : (Finset.univ : Finset (Equiv.Perm (Fin (n+2)))) ⊆ bad := by
    intro s _
    have hs := h s
    simp only [Injective] at hs
    push Not at hs
    obtain ⟨i,j,hc,hij⟩ := hs
    have hj : s i ≠ s j := fun hj => hij (s.injective hj)
    have addBad {i j : Fin (n+2)} (hij : i ≠ j) (hlt : s i < s j)
        (hc : M i (s i) = M j (s j)) : s ∈ bad := by
      apply Finset.mem_biUnion.mpr
      exact ⟨(i,j,s i,s j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hij,hlt,hc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,rfl⟩⟩
    rcases lt_or_gt_of_ne hj with hm|hm
    · exact addBad hij hm hc
    · exact addBad hij.symm hm hc.symm
  have hb := (Finset.card_le_card hAll).trans hBnd
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ,
    Nat.factorial_succ, ← mul_assoc] at hb
  exact (not_lt_of_ge hb) (Nat.mul_lt_mul_of_pos_right hE (Nat.factorial_pos _))

#print axioms matching_of_event_bound
end SunDistinctPowers.EightLocal
