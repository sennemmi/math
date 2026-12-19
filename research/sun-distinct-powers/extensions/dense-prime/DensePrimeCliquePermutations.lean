import DensePrimeCliquePoly
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

/-! Finite switch coupling for two-cell events in a random permutation.
The inverse-switch idea is also developed in the repository
module explore-mp-bypass/PermutationCoupling.lean; this version connects
its counting argument to the four-clique criterion and actual board lines.
The inverse switch records one arbitrary image and one image different
from the first fixed column; thus the fibre factor is n(n-1). -/
namespace DensePrime.CliquePermutations

open DensePrime.CliqueLLL DensePrime.CliquePoly

variable {ι : Type*} [DecidableEq ι]

structure Assignment (ι : Type*) where
  r₁ : ι
  r₂ : ι
  c₁ : ι
  c₂ : ι
  rows_ne : r₁ ≠ r₂
  cols_ne : c₁ ≠ c₂

def rows (a : Assignment ι) : Finset ι := {a.r₁,a.r₂}
def cols (a : Assignment ι) : Finset ι := {a.c₁,a.c₂}

def Holds (a : Assignment ι) (σ : Equiv.Perm ι) : Prop :=
  σ a.r₁ = a.c₁ ∧ σ a.r₂ = a.c₂

def Separate (a b : Assignment ι) : Prop :=
  Disjoint (rows a) (rows b) ∧ Disjoint (cols a) (cols b)

def fix (σ : Equiv.Perm ι) (r c : ι) : Equiv.Perm ι :=
  Equiv.swap c (σ r) * σ

@[simp] theorem fix_value (σ : Equiv.Perm ι) (r c : ι) : fix σ r c r = c := by
  simp [fix,Equiv.Perm.mul_apply]

theorem fix_other (σ : Equiv.Perm ι) (r c j : ι)
    (hjr : j ≠ r) (hc : σ j ≠ c) : fix σ r c j = σ j := by
  have hv : σ j ≠ σ r := fun e => hjr (σ.injective e)
  simpa only [fix,Equiv.Perm.mul_apply] using Equiv.swap_apply_of_ne_of_ne hc hv

def force (a : Assignment ι) (σ : Equiv.Perm ι) : Equiv.Perm ι :=
  fix (fix σ a.r₁ a.c₁) a.r₂ a.c₂

theorem holds_force (a : Assignment ι) (σ : Equiv.Perm ι) : Holds a (force a σ) := by
  have h := fix_value σ a.r₁ a.c₁
  have hn : fix σ a.r₁ a.c₁ a.r₁ ≠ a.c₂ := by
    rw [h]
    exact a.cols_ne
  constructor
  · exact (fix_other _ _ _ _ a.rows_ne hn).trans h
  · exact fix_value _ _ _

private theorem fix_preserves (b : Assignment ι) (σ : Equiv.Perm ι) (r c : ι)
    (hr : r ∉ rows b) (hc : c ∉ cols b) (h : Holds b σ) :
    Holds b (fix σ r c) := by
  have hn₁ : b.r₁ ≠ r := fun e => hr (e ▸ (by simp [rows] : b.r₁ ∈ rows b))
  have hn₂ : b.r₂ ≠ r := fun e => hr (e ▸ (by simp [rows] : b.r₂ ∈ rows b))
  have hc₁ : σ b.r₁ ≠ c := by
    rw [h.1]
    exact fun e => hc (e ▸ (by simp [cols] : b.c₁ ∈ cols b))
  have hc₂ : σ b.r₂ ≠ c := by
    rw [h.2]
    exact fun e => hc (e ▸ (by simp [cols] : b.c₂ ∈ cols b))
  exact ⟨(fix_other _ _ _ _ hn₁ hc₁).trans h.1,(fix_other _ _ _ _ hn₂ hc₂).trans h.2⟩

/-- Forcing the two cells of a preserves any already true, separated event. -/
theorem force_preserves {a b : Assignment ι} (hsep : Separate a b)
    {σ : Equiv.Perm ι} (h : Holds b σ) : Holds b (force a σ) := by
  have hr₁ : a.r₁ ∉ rows b := Finset.disjoint_left.mp hsep.1 (by simp [rows])
  have hr₂ : a.r₂ ∉ rows b := Finset.disjoint_left.mp hsep.1 (by simp [rows])
  have hc₁ : a.c₁ ∉ cols b := Finset.disjoint_left.mp hsep.2 (by simp [cols])
  have hc₂ : a.c₂ ∉ cols b := Finset.disjoint_left.mp hsep.2 (by simp [cols])
  exact fix_preserves b _ _ _ hr₂ hc₂ (fix_preserves b σ _ _ hr₁ hc₁ h)

abbrev Second (a : Assignment ι) := {y : ι // y ≠ a.c₁}

def undo (a : Assignment ι) (τ : Equiv.Perm ι) (x : ι) (y : Second a) :
    Equiv.Perm ι :=
  Equiv.swap a.c₁ x * (Equiv.swap a.c₂ y.val * τ)

/-- The forced permutation and both recorded images reconstruct the input of
undo. This avoids any appeal to independence of permutation cells. -/
theorem undo_recover (a : Assignment ι) (τ : Equiv.Perm ι) (x : ι) (y : Second a)
    (ht : Holds a τ) :
    force a (undo a τ x y) = τ ∧ undo a τ x y a.r₁ = x ∧
      fix (undo a τ x y) a.r₁ a.c₁ a.r₂ = y.val := by
  let V : Equiv.Perm ι := Equiv.swap a.c₂ y.val * τ
  let σ := undo a τ x y
  have hv₁ : V a.r₁ = a.c₁ := by
    simp only [V,Equiv.Perm.mul_apply,ht.1]
    exact Equiv.swap_apply_of_ne_of_ne a.cols_ne (Ne.symm y.property)
  have hv₂ : V a.r₂ = y.val := by simp [V,Equiv.Perm.mul_apply,ht.2]
  have hσ₁ : σ a.r₁ = x := by
    change (Equiv.swap a.c₁ x * V) a.r₁ = x
    simp [Equiv.Perm.mul_apply,hv₁]
  have hfix₁ : fix σ a.r₁ a.c₁ = V := by
    ext i
    simp only [fix,Equiv.Perm.mul_apply,hσ₁]
    change Equiv.swap a.c₁ x (Equiv.swap a.c₁ x (V i)) = V i
    simp
  have hfix₂ : force a σ = τ := by
    unfold force
    rw [hfix₁]
    ext i
    simp only [fix,Equiv.Perm.mul_apply,hv₂]
    change Equiv.swap a.c₂ y.val (Equiv.swap a.c₂ y.val (τ i)) = τ i
    simp
  refine ⟨hfix₂,hσ₁,?_⟩
  rw [hfix₁]
  exact hv₂

section Finite

variable [Fintype ι] {β : Type*} [DecidableEq β]

noncomputable def samples (a : Assignment ι) : Finset (Equiv.Perm ι) := by
  classical
  exact Finset.univ.filter (Holds a)

@[simp] theorem mem_samples {a : Assignment ι} {σ : Equiv.Perm ι} :
    σ ∈ samples a ↔ Holds a σ := by
  classical
  simp [samples]

noncomputable def sampleEvents (D : β → Assignment ι) (a : β) :
    Finset (Equiv.Perm ι) := samples (D a)

theorem card_second (a : Assignment ι) :
    Fintype.card (Second a) = Fintype.card ι - 1 := by
  have h := Fintype.card_of_subtype (Finset.univ.erase a.c₁)
    (fun v : ι => (by simp : v ∈ Finset.univ.erase a.c₁ ↔ v ≠ a.c₁))
  simpa [Finset.card_erase_of_mem (Finset.mem_univ _)] using h

theorem card_ge_two (a : Assignment ι) : 2 ≤ Fintype.card ι := by
  have hcard : ({a.r₁,a.r₂} : Finset ι).card = 2 :=
    Finset.card_eq_two.mpr ⟨_,_,a.rows_ne,rfl⟩
  simpa only [hcard,Finset.card_univ] using
    Finset.card_le_card (Finset.subset_univ ({a.r₁,a.r₂} : Finset ι))

/-- Actual lopsided counting for permutation forcing. No probability-space
hypotheses are left over: only the event separation is required. -/
theorem permutation_lopsided (D : β → Assignment ι) (a : β) (V : Finset β)
    (hsep : ∀ b ∈ V, Separate (D a) (D b)) :
    ((avoiding (sampleEvents D) V ∩ sampleEvents D a).card : ℝ) ≤
      (1 / ((Fintype.card ι * (Fintype.card ι-1) : ℕ) : ℝ)) *
        ((avoiding (sampleEvents D) V).card : ℝ) := by
  let A := avoiding (sampleEvents D) V ∩ sampleEvents D a
  let B := avoiding (sampleEvents D) V
  let X := Second (D a)
  let F : ↥A × ι × X → ↥B := fun z =>
    ⟨undo (D a) z.1.val z.2.1 z.2.2, by
      obtain ⟨hV,ha⟩ := Finset.mem_inter.mp z.1.property
      have ht : Holds (D a) z.1.val := mem_samples.mp ha
      apply mem_avoiding.mpr
      intro b hb hc
      have hU : Holds (D b) (undo (D a) z.1.val z.2.1 z.2.2) := mem_samples.mp hc
      have hForce := force_preserves (hsep b hb) hU
      rw [(undo_recover (D a) z.1.val z.2.1 z.2.2 ht).1] at hForce
      exact mem_avoiding.mp hV b hb (mem_samples.mpr hForce)⟩
  have hF : Function.Injective F := by
    intro z w he
    have hzw : undo (D a) z.1.val z.2.1 z.2.2 = undo (D a) w.1.val w.2.1 w.2.2 :=
      congrArg (fun x : ↥B => x.val) he
    have hz : Holds (D a) z.1.val := mem_samples.mp (Finset.mem_inter.mp z.1.property).2
    have hw : Holds (D a) w.1.val := mem_samples.mp (Finset.mem_inter.mp w.1.property).2
    obtain ⟨hz₁,hz₂,hz₃⟩ := undo_recover (D a) z.1.val z.2.1 z.2.2 hz
    obtain ⟨hw₁,hw₂,hw₃⟩ := undo_recover (D a) w.1.val w.2.1 w.2.2 hw
    have h₁ : z.1.val = w.1.val :=
      hz₁.symm.trans ((congrArg (force (D a)) hzw).trans hw₁)
    have h₂ : z.2.1 = w.2.1 :=
      hz₂.symm.trans ((congrArg (fun σ : Equiv.Perm ι => σ (D a).r₁) hzw).trans hw₂)
    have h₃ : z.2.2.val = w.2.2.val :=
      hz₃.symm.trans ((congrArg (fun σ : Equiv.Perm ι =>
        fix σ (D a).r₁ (D a).c₁ (D a).r₂) hzw).trans hw₃)
    exact Prod.ext (Subtype.ext h₁) (Prod.ext h₂ (Subtype.ext h₃))
  have hcard := Fintype.card_le_of_injective F hF
  change Fintype.card (↥A × ι × Second (D a)) ≤ Fintype.card (↥B) at hcard
  rw [Fintype.card_prod,Fintype.card_prod,card_second,Fintype.card_coe,Fintype.card_coe] at hcard
  let N : ℕ := Fintype.card ι * (Fintype.card ι - 1)
  have hn : 0 < N := by
    have h := card_ge_two (D a)
    exact Nat.mul_pos (by omega) (by omega)
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hreal : (A.card : ℝ) * (N : ℝ) ≤ (B.card : ℝ) := by
    change A.card * N ≤ B.card at hcard
    exact_mod_cast hcard
  change (A.card : ℝ) ≤ (1/(N : ℝ))*(B.card : ℝ)
  calc
    _ ≤ (B.card : ℝ)/(N : ℝ) := (le_div_iff₀ hn').mpr hreal
    _ = _ := by ring

end Finite

#print axioms holds_force
#print axioms force_preserves
#print axioms undo_recover
#print axioms permutation_lopsided

end DensePrime.CliquePermutations


/-! Wiring the two-swap result to the four lines of an actual colored board.
Rows of each collision event are ordered, so each pair of conflicting
cells contributes exactly one event. -/
namespace DensePrime.CliqueBoard

open DensePrime.CliqueLLL DensePrime.CliquePoly DensePrime.CliquePermutations

variable {ι Γ : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq Γ]

abbrev Collision (q : ι → ι → Γ) :=
  {v : (ι × ι) × (ι × ι) // v.1.1 < v.1.2 ∧ v.2.1 ≠ v.2.2 ∧
      q v.1.1 v.2.1 = q v.1.2 v.2.2}

def event {q : ι → ι → Γ} (a : Collision q) : Assignment ι :=
  ⟨a.val.1.1,a.val.1.2,a.val.2.1,a.val.2.2,ne_of_lt a.property.1,a.property.2.1⟩

noncomputable def rowLine (q : ι → ι → Γ) (i : ι) : Finset (Collision q) :=
  Finset.univ.filter (fun a => i ∈ rows (event a))

noncomputable def colLine (q : ι → ι → Γ) (i : ι) : Finset (Collision q) :=
  Finset.univ.filter (fun a => i ∈ cols (event a))

@[simp] theorem mem_rowLine {q : ι → ι → Γ} {i : ι} {a : Collision q} :
    a ∈ rowLine q i ↔ i ∈ rows (event a) := by simp [rowLine]

@[simp] theorem mem_colLine {q : ι → ι → Γ} {i : ι} {a : Collision q} :
    a ∈ colLine q i ↔ i ∈ cols (event a) := by simp [colLine]

noncomputable def closed {q : ι → ι → Γ} (a : Collision q) : Finset (Collision q) :=
  ((rowLine q (event a).r₁ ∪ rowLine q (event a).r₂) ∪ colLine q (event a).c₁) ∪
    colLine q (event a).c₂

theorem mem_closed {q : ι → ι → Γ} {a b : Collision q} :
    b ∈ closed a ↔ (∃ i, i ∈ rows (event a) ∧ i ∈ rows (event b)) ∨
                         (∃ i, i ∈ cols (event a) ∧ i ∈ cols (event b)) := by
  simp only [closed,Finset.mem_union,mem_rowLine,mem_colLine]
  constructor
  · rintro (((h | h) | h) | h)
    · exact Or.inl ⟨_,by simp [rows],h⟩
    · exact Or.inl ⟨_,by simp [rows],h⟩
    · exact Or.inr ⟨_,by simp [cols],h⟩
    · exact Or.inr ⟨_,by simp [cols],h⟩
  · rintro (⟨i,ha,hb⟩ | ⟨i,ha,hb⟩)
    · have he : i = (event a).r₁ ∨ i = (event a).r₂ := by simpa [rows] using ha
      rcases he with rfl | rfl
      · exact Or.inl (Or.inl (Or.inl hb))
      · exact Or.inl (Or.inl (Or.inr hb))
    · have he : i = (event a).c₁ ∨ i = (event a).c₂ := by simpa [cols] using ha
      rcases he with rfl | rfl
      · exact Or.inl (Or.inr hb)
      · exact Or.inr hb

theorem closed_self {q : ι → ι → Γ} (a : Collision q) : a ∈ closed a :=
  mem_closed.mpr (Or.inl ⟨(event a).r₁,by simp [rows],by simp [rows]⟩)

theorem closed_symm {q : ι → ι → Γ} (a b : Collision q) :
    a ∈ closed b ↔ b ∈ closed a := by
  rw [mem_closed,mem_closed]
  constructor
  · rintro (⟨i,ha,hb⟩ | ⟨i,ha,hb⟩)
    · exact Or.inl ⟨i,hb,ha⟩
    · exact Or.inr ⟨i,hb,ha⟩
  · rintro (⟨i,ha,hb⟩ | ⟨i,ha,hb⟩)
    · exact Or.inl ⟨i,hb,ha⟩
    · exact Or.inr ⟨i,hb,ha⟩

theorem row_clique (q : ι → ι → Γ) (i : ι) : IsClique closed (rowLine q i) := by
  intro a b ha hb _
  exact mem_closed.mpr (Or.inl ⟨i,mem_rowLine.mp hb,mem_rowLine.mp ha⟩)

theorem col_clique (q : ι → ι → Γ) (i : ι) : IsClique closed (colLine q i) := by
  intro a b ha hb _
  exact mem_closed.mpr (Or.inr ⟨i,mem_colLine.mp hb,mem_colLine.mp ha⟩)

private theorem separated_of_not_closed {q : ι → ι → Γ} {a b : Collision q}
    (h : b ∉ closed a) : Separate (event a) (event b) :=
  ⟨Finset.disjoint_left.mpr (fun _ hi hj => h (mem_closed.mpr (Or.inl ⟨_,hi,hj⟩))),
   Finset.disjoint_left.mpr (fun _ hi hj => h (mem_closed.mpr (Or.inr ⟨_,hi,hj⟩)))⟩

/-- Four-clique bound for an actual matching board, assuming only the given
cardinality bounds for each row and column line. In particular no separate
independence or lopsided probability hypothesis remains. -/
theorem rainbow_of_line_loads (q : ι → ι → Γ) (R C : ℕ) (μ : ℝ)
    (hμ : 0 ≤ μ) (hR : ∀ i, (rowLine q i).card ≤ R)
    (hC : ∀ i, (colLine q i).card ≤ C)
    (hbudget :
      (1 / ((Fintype.card ι * (Fintype.card ι-1) : ℕ) : ℝ)) *
      (1+μ) * (1+(R : ℝ)*μ)^2 * (1+(C : ℝ)*μ)^2 ≤ μ) :
    ∃ σ : Equiv.Perm ι, Function.Injective (fun i => q i (σ i)) := by
  let p : ℝ := 1 / ((Fintype.card ι * (Fintype.card ι - 1) : ℕ) : ℝ)
  let E : Collision q → Finset (Equiv.Perm ι) := sampleEvents event
  have hp : 0 ≤ p := div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hLop (a : Collision q) (V : Finset (Collision q)) (hdis : Disjoint V (closed a)) :
      ((avoiding E V ∩ E a).card : ℝ) ≤ p * ((avoiding E V).card : ℝ) := by
    exact permutation_lopsided event a V (fun b hb =>
      separated_of_not_closed (Finset.disjoint_left.mp hdis hb))
  obtain ⟨σ,hσ⟩ := four_clique_exists (N:=closed)
    (L₁:=fun a => rowLine q (event a).r₁) (L₂:=fun a => rowLine q (event a).r₂)
    (L₃:=fun a => colLine q (event a).c₁) (L₄:=fun a => colLine q (event a).c₂)
    E hp hμ closed_self closed_symm (fun _ => rfl)
    (fun _ => row_clique _ _) (fun _ => row_clique _ _)
    (fun _ => col_clique _ _) (fun _ => col_clique _ _)
    (fun _ => hR _) (fun _ => hR _) (fun _ => hC _) (fun _ => hC _)
    hbudget hLop Finset.univ
  refine ⟨σ,?_⟩
  intro i j he
  change q i (σ i) = q j (σ j) at he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · let a : Collision q := ⟨((i,j),(σ i,σ j)),h,fun e => hn (σ.injective e),he⟩
    have ht : Holds (event a) σ := ⟨rfl,rfl⟩
    exact hσ a (Finset.mem_univ a) (mem_samples.mpr ht)
  · let a : Collision q := ⟨((j,i),(σ j,σ i)),h,fun e => hn (σ.injective e.symm),he.symm⟩
    have ht : Holds (event a) σ := ⟨rfl,rfl⟩
    exact hσ a (Finset.mem_univ a) (mem_samples.mpr ht)

#print axioms row_clique
#print axioms col_clique
#print axioms rainbow_of_line_loads

end DensePrime.CliqueBoard
