import Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Module.Basic

/-! A proof-producing checker. `Cert` derivations can be shared as previous
theorems, giving a DAG; cyclic references are rejected by the Lean kernel.
All coefficient operations have integer coefficients; no division is used. -/
namespace Sun34.DAG
universe u v
variable {V : Type u} [AddCommGroup V] {G : Type v} [AddCommGroup G]

def combo : List ℤ → List V → V
  | z :: zs, r :: rs => z • r + combo zs rs
  | _, _ => 0

def Holds (φ : V →+ G) (rows : List V) : Prop :=
  ∀ x ∈ rows, φ x = 0

theorem combo_zero (φ : V →+ G) (z : List ℤ) (rs : List V)
    (hz : Holds φ rs) : φ (combo z rs) = 0 := by
  induction z generalizing rs with
  | nil => simp [combo]
  | cons k ks ih =>
    cases rs with
    | nil => simp [combo]
    | cons r rs =>
      have hr := hz r (List.mem_cons_self ..)
      have ht : Holds φ rs := fun x hx => hz x (List.mem_cons_of_mem _ hx)
      simp [combo, map_zsmul, hr, ih rs ht]

def coll {n : ℕ} (u v : Fin n → V) (s : Bool) (π : Equiv.Perm (Fin n)) (i j : Fin n) : V :=
  value s (u i) (v (π i)) - value s (u j) (v (π j))

def diff {n : ℕ} (u v : Fin n → V) (s : Bool) (i j : Fin n) : V :=
  if s then v i - v j else u i - u j

inductive Cert {n : ℕ} (u v : Fin n → V) : List V → Prop where
  | dup (rs : List V) (s : Bool) (i j : Fin n) (hne : i ≠ j) (z : List ℤ)
      (hz : combo z rs = diff u v s i j) : Cert u v rs
  | branch (rs : List V) (s : Bool) (π : Equiv.Perm (Fin n))
      (next : ∀ i j, i < j → Cert u v (coll u v s π i j :: rs)) : Cert u v rs
  | castRows (rs : List V) (z : List (List ℤ)) {target : List V}
      (hz : z.map (fun w => combo w rs) = target)
      (child : Cert u v target) : Cert u v rs

theorem Cert.sound {n : ℕ} {u v : Fin n → V} {rs : List V} (cert : Cert u v rs)
    (φ : V →+ G) (hu : Function.Injective (φ ∘ u)) (hv : Function.Injective (φ ∘ v))
    (h : Holds φ rs) : EitherMatch (φ ∘ u) (φ ∘ v) := by
  classical
  induction cert with
  | dup rs s i j hne z hz =>
    have hc := combo_zero φ z rs h
    rw [hz] at hc
    cases s with
    | false => exact (hne (hu (by simpa [diff, sub_eq_zero] using hc))).elim
    | true => exact (hne (hv (by simpa [diff, sub_eq_zero] using hc))).elim
  | branch rs s π next ih =>
    let t (i : Fin n) := value s (φ (u i)) (φ (v (π i)))
    by_cases hi : Function.Injective t
    · cases s with
      | false => exact Or.inl ⟨π, hi⟩
      | true => exact Or.inr ⟨π, hi⟩
    · simp only [Function.Injective, not_forall] at hi
      obtain ⟨i,j,hij⟩ := hi
      obtain ⟨heq,hne⟩ := hij
      have same {a b : Fin n} (hab : t a = t b) : φ (coll u v s π a b) = 0 := by
        cases s <;> simpa [coll, t, value, sub_eq_zero] using hab
      have hold {a b : Fin n} (hab : t a = t b) : Holds φ (coll u v s π a b :: rs) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact same hab
        · exact h x hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ih i j hlt (hold heq)
      · exact ih j i hgt (hold heq.symm)
  | castRows rs z hz child ih =>
    apply ih
    intro x hx
    rw [← hz] at hx
    rcases List.mem_map.mp hx with ⟨w, -, rfl⟩
    exact combo_zero φ w rs h

#print axioms Cert.sound
end Sun34.DAG
