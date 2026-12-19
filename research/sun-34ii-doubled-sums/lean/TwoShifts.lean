import Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel

namespace Sun34.Binary
open Finset
universe u
variable {G : Type u} [AddCommGroup G]

/-- A permutation can move any chosen subset onto one of the same size. -/
theorem perm_mem {I : Type*} [Fintype I] (P Q : Finset I) (h : P.card = Q.card) :
    ∃ π : Equiv.Perm I, ∀ i, π i ∈ Q ↔ i ∈ P := by
  classical
  let f : (↑P : Type _) ≃ (↑Q : Type _) := Fintype.equivOfCardEq (by simpa using h)
  let f' : {x : I // x ∉ P} ≃ {x : I // x ∉ Q} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl (·∈P) (·∈Q) (by simpa using h))
  let π := (Equiv.sumCompl (·∈P)).symm.trans <| (f.sumCongr f').trans (Equiv.sumCompl (·∈Q))
  refine ⟨π, fun i => ?_⟩
  by_cases hp : i ∈ P
  · simp [π, hp, Equiv.sumCompl_symm_apply_of_pos hp]
  · simp [π, hp, Equiv.sumCompl_symm_apply_of_neg hp]
    exact (f' ⟨i,hp⟩).property

def Closed {I : Type*} (a : I → G) (t : G) (P : Finset I) : Prop :=
  ∀ i ∈ P, ∀ j, a j = a i+t → j ∈ P

/-- A set of assigned rows which is closed under the partially defined shift
gives a genuine permutation of the original labels, not merely of their images. -/
theorem ofClosed {I : Type*} [Fintype I] [DecidableEq G] (a b : I → G)
    (ha : Function.Injective a) (base t : G) (labels : ∀ i, b i + b i = base ∨ b i+b i=base+t)
    (P : Finset I) (hP : Closed a t P)
    (hcard : P.card = (univ.filter fun i => b i + b i = base+t).card) : Matches a b false := by
  classical
  let Q := univ.filter fun i => b i + b i = base+t
  obtain ⟨π,hπ⟩ := perm_mem P Q hcard
  have move (i : I) : b (π i)+b (π i) = if i ∈ P then base+t else base := by
    by_cases hi : i∈P
    · simpa [Q, hi] using (hπ i).2 hi
    · have no := (hπ i).not.mpr hi
      have hn : b (π i) + b (π i) ≠ base+t := by simpa [Q] using no
      simpa [hi] using (labels (π i)).resolve_right hn
  refine ⟨π, ?_⟩
  intro i j h
  change a i + (b (π i)+b (π i)) = a j + (b (π j)+b (π j)) at h
  rw [move,move] at h
  by_cases hi : i∈P <;> by_cases hj : j∈P <;> simp [hi,hj] at h
  · exact ha h
  · have eq : a j = a i+t := add_right_cancel (b:=base) (by simpa [add_assoc, add_comm, add_left_comm] using h.symm)
    exact (hj (hP i hi j eq)).elim
  · have eq : a i = a j+t := add_right_cancel (b:=base) (by simpa [add_assoc, add_comm, add_left_comm] using h)
    exact (hi (hP j hj i eq)).elim
  · exact ha h

def HasOrbit {I : Type*} (a : I → G) (t : G) : Prop :=
  ∃ i, ∀ k : ℕ, ∃ j, a j = a i + k • t

theorem all_quotas_of_no_orbit {I : Type*} [Fintype I] (a : I → G) (t : G) (ho : ¬ HasOrbit a t)
    (k : ℕ) (hk : k ≤ Fintype.card I) : ∃ P : Finset I, P.card = k ∧ Closed a t P := by
  classical
  induction k with
  | zero => exact ⟨∅,rfl,by simp [Closed]⟩
  | succ k ih =>
    obtain ⟨P,hkP,hP⟩ := ih (by omega)
    have miss : ∃ i, i ∉ P := by
      by_contra! h
      have hi : P = univ := Finset.eq_univ_of_forall h
      rw [hi, Finset.card_univ] at hkP
      omega
    have sink : ∃ i, i ∉ P ∧ ∀ j, a j = a i+t → j ∈ P := by
      by_contra! h
      obtain ⟨i,hi⟩ := miss
      apply ho
      refine ⟨i, fun n => ?_⟩
      have walk : ∀ n : ℕ, ∃ j, j ∉ P ∧ a j = a i+n•t := by
        intro n
        induction n with
        | zero => exact ⟨i,hi,by simp⟩
        | succ k ih =>
          obtain ⟨j,hj,eq⟩ := ih
          obtain ⟨l,h₁,h₂⟩ := h j hj
          exact ⟨l,h₂,by rw [h₁,eq,succ_nsmul,add_assoc]⟩
      obtain ⟨j,-,hj⟩ := walk n
      exact ⟨j,hj⟩
    obtain ⟨i,hi,successor⟩ := sink
    refine ⟨insert i P,by simp [hi,hkP], ?_⟩
    intro x hx y hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_of_mem (successor _ hxy)
    · exact Finset.mem_insert_of_mem (hP x hx y hxy)

theorem two_shifts_of_no_orbit {I : Type*} [Fintype I] (a b : I → G) (ha : Function.Injective a)
    (base t : G) (h : ∀ i, b i+b i=base ∨ b i+b i=base+t) (ho : ¬HasOrbit a t) : Matches a b false := by
  classical
  let k := (univ.filter fun i => b i + b i = base+t).card
  obtain ⟨P, hc, hp⟩ := all_quotas_of_no_orbit a t ho k (Finset.card_le_univ _)
  exact ofClosed a b ha base t h P hp hc

#print axioms two_shifts_of_no_orbit
end Sun34.Binary
