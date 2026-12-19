import OrbitCapacity
import Mathlib.Tactic.Abel

namespace Sun34.Binary
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Quota obstruction for a two-cycle forces exact tiling and an odd quota. -/
lemma reject_two {A : Finset G} {t : G} {k : ℕ} (hord : addOrderOf t = 2)
    (hk : k ≤ A.card) (bad : ¬ Allowed A t k) : Stable A t ∧ k % 2 = 1 := by
  obtain ⟨f,u,cf,st,hq⟩ := quotas A t (by omega)
  rw [hord] at cf hq
  have split : ∀ j ≤ f, ∀ v ≤ u, k ≠ 2*j+v := by
    intro j hj v hv e
    apply bad
    simpa [e] using hq j hj v hv
  have hu : u = 0 := by
    by_contra hu
    by_cases hl : k ≤ 2*f
    · exact split (k/2) (by omega) (k%2) (by omega) (by omega)
    · exact split f le_rfl (k-2*f) (by omega) (by omega)
  refine ⟨st.mp hu,?_⟩
  by_contra ho
  exact split (k/2) (by omega) 0 (by omega) (by omega)

/-- A four-cycle rejection with even ambient size and quota likewise forces
tiling without any chain. -/
lemma reject_four_even {A : Finset G} {t : G} {k : ℕ} (hord : addOrderOf t = 4)
    (hk : k ≤ A.card) (hn : A.card % 2 = 0) (hev : k % 2 = 0)
    (bad : ¬ Allowed A t k) : Stable A t := by
  obtain ⟨f,u,cf,st,hq⟩ := quotas A t (by omega)
  rw [hord] at cf hq
  apply st.mp
  by_contra hu
  have split : ∀ j ≤ f, ∀ v ≤ u, k ≠ 4*j+v := by
    intro j hj v hv e
    apply bad
    simpa [e] using hq j hj v hv
  by_cases hl : k ≤ 4*f
  · exact split (k/4) (by omega) (k%4) (by omega) (by omega)
  · exact split f le_rfl (k-4*f) (by omega) (by omega)

lemma even_stable {A : Finset G} {t : G} (hord : addOrderOf t = 2) (hs : Stable A t) :
    A.card % 2 = 0 := by
  obtain ⟨f,u,cf,st,-⟩ := quotas A t (by omega)
  have eu := st.mpr hs
  rw [hord] at cf
  omega

lemma even_fibre {A : Finset G} {t : G} (hord : addOrderOf t = 2) (hs : Stable A t) (v : G) :
    (A.filter fun x => x+x=v).card % 2 = 0 := by
  apply even_stable hord
  have h2 : t+t=0 := by
    have h := addOrderOf_nsmul_eq_zero t
    rw [hord,two_nsmul] at h
    exact h
  intro x hx
  obtain ⟨hx,eq⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hs _ hx,?_⟩
  calc x+t+(x+t)=x+x+(t+t) := by abel
       _=v := by simp [h2,eq]

/-- An orbit with two possible doubled labels either has involutive step,
or has order four and its double equals the other label difference. -/
lemma classify_orbit {A : Finset G} {t α s : G} (ht : t ≠ 0) (orb : Orbit A t)
    (lab : ∀ x ∈ A, x+x = α ∨ x+x = α+s) :
    addOrderOf t = 2 ∨ (addOrderOf t = 4 ∧ s=t+t ∧ addOrderOf s=2) := by
  by_cases invol : t+t=0
  · exact Or.inl (addOrderOf_eq_prime (by simpa [two_nsmul] using invol) ht)
  obtain ⟨x,hx⟩ := orb
  let z := x+x
  let u := t+t
  have hu : u ≠ 0 := invol
  have labs (k : ℕ) : z+k•u=α ∨ z+k•u=α+s := by
    have e : (x+k•t)+(x+k•t)=z+k•u := by dsimp [z,u]; rw [nsmul_add]; abel
    simpa only [e] using lab _ (hx k)
  have l0 : z=α ∨ z=α+s := by simpa using labs 0
  have l1 : z+u=α ∨ z+u=α+s := by simpa using labs 1
  have l2 : z+u+u=α ∨ z+u+u=α+s := by simpa [two_nsmul,add_assoc] using labs 2
  have neq (a : G) : a+u ≠ a := fun e => hu (add_left_cancel (show a+u=a+0 by simpa using e))
  have diff := neq z
  have diff' := neq (z+u)
  have back : z+u+u=z := by rcases l0 with h|h <;> rcases l1 with j|j <;> rcases l2 with v|v <;> grind
  have hh : u+u=0 := add_left_cancel (show z+(u+u)=z+0 by simpa [add_assoc] using back)
  have su : s=u := by
    rcases l0 with h | h
    · rcases l1 with e | e
      · exact (diff (e.trans h.symm)).elim
      · exact (add_left_cancel (show α+u=α+s by simpa [h] using e)).symm
    · rcases l1 with e | e
      · have flip : α+u=z := by rw [← e,back]
        exact add_left_cancel (show α+s=α+u by rw [flip,h])
      · exact (diff (e.trans h.symm)).elim
  have ord4 : addOrderOf t=4 := by
    apply addOrderOf_eq_prime_pow (p:=2) (n:=1)
    · simpa [two_nsmul] using invol
    · change (4:ℕ)•t=0
      have eq4 : (4:ℕ)•t=(t+t)+(t+t) := by abel
      exact eq4.trans hh
  exact Or.inr ⟨ord4,su, addOrderOf_eq_prime (by simpa [su,two_nsmul] using hh) (by simpa [su] using hu)⟩

#print axioms reject_two
#print axioms reject_four_even
#print axioms classify_orbit
end Sun34.Binary