import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Data.Set.Basic

/-! Cocycle integration on an abstract symmetric gain graph. Every closed
walk is assumed to have gain one; a smaller set of cycle checks is not
asserted. Injection of a reduced potential requires a separate separation
hypothesis (it is false for an arbitrary gain graph). -/
namespace DensePrime.GainPaths

universe u g
variable {V : Type u} {G : Type g} {adj : V → V → Prop}

inductive Walk (adj : V → V → Prop) : V → V → Type u where
  | nil (a : V) : Walk adj a a
  | snoc {a b c : V} (w : Walk adj a b) (e : adj b c) : Walk adj a c

namespace Walk

def append {a b c : V} (p : Walk adj a b) : Walk adj b c → Walk adj a c
  | .nil _ => p
  | .snoc q e => .snoc (append p q) e

def reverse (symm : ∀ {a b}, adj a b → adj b a) {a b : V} :
    Walk adj a b → Walk adj b a
  | .nil _ => .nil _
  | .snoc p e => append (.snoc (.nil _) (symm e)) (reverse symm p)

end Walk

section Group

variable [Group G]

def gain (m : ∀ {a b}, adj a b → G) {a b : V} : Walk adj a b → G
  | .nil _ => 1
  | .snoc p e => gain m p * m e

theorem gain_append (m : ∀ {a b}, adj a b → G) {a b c : V}
    (p : Walk adj a b) (q : Walk adj b c) :
    gain m (p.append q) = gain m p * gain m q := by
  induction q with
  | nil => simp [Walk.append, gain]
  | snoc q e ih => simp only [Walk.append, gain, ih, mul_assoc]

theorem gain_reverse (symm : ∀ {a b}, adj a b → adj b a)
    (m : ∀ {a b}, adj a b → G)
    (hrev : ∀ {a b} (e : adj a b), m (symm e) = (m e)⁻¹)
    {a b : V} (p : Walk adj a b) :
    gain m (p.reverse symm) = (gain m p)⁻¹ := by
  induction p with
  | nil => simp [Walk.reverse, gain]
  | snoc p e ih =>
    simp only [Walk.reverse, gain_append, gain, one_mul, ih, mul_inv_rev]
    rw [hrev e]

theorem gain_path_independent (symm : ∀ {a b}, adj a b → adj b a)
    (m : ∀ {a b}, adj a b → G)
    (hrev : ∀ {a b} (e : adj a b), m (symm e) = (m e)⁻¹)
    (hclosed : ∀ a (p : Walk adj a a), gain m p = 1)
    {a b : V} (p q : Walk adj a b) : gain m p = gain m q := by
  have h := hclosed a (p.append (q.reverse symm))
  rw [gain_append, gain_reverse symm m hrev] at h
  calc
    gain m p = (gain m p * (gain m q)⁻¹) * gain m q := by simp [mul_assoc]
    _ = gain m q := by rw [h, one_mul]

private theorem gain_transport_source (m : ∀ {a b}, adj a b → G)
    {a b c : V} (e : a = b) (p : Walk adj a c) :
    gain m (e ▸ p : Walk adj b c) = gain m p := by
  cases e
  rfl

private theorem choose_of_equal_sets {S T : Set V} (hS : S.Nonempty)
    (hT : T.Nonempty) (h : S = T) : Classical.choose hS = Classical.choose hT := by
  subst T
  rfl

/-- Choose one root in each component, and integrate along a walk from that
root. Finite graph cardinality is not needed. The potential is proved to
reflect every oriented edge. -/
theorem exists_potential (symm : ∀ {a b}, adj a b → adj b a)
    (m : ∀ {a b}, adj a b → G)
    (hrev : ∀ {a b} (e : adj a b), m (symm e) = (m e)⁻¹)
    (hclosed : ∀ a (p : Walk adj a a), gain m p = 1) :
    ∃ P : V → G, ∀ {a b} (e : adj a b), P b = P a * m e := by
  classical
  let component (b : V) : Set V := {a | Nonempty (Walk adj a b)}
  have hn (b : V) : (component b).Nonempty := ⟨b, ⟨Walk.nil b⟩⟩
  let root (b : V) := Classical.choose (hn b)
  have stem_exists (b : V) : Nonempty (Walk adj (root b) b) := Classical.choose_spec (hn b)
  let stem (b : V) : Walk adj (root b) b := Classical.choice (stem_exists b)
  refine ⟨fun b => gain m (stem b), ?_⟩
  intro a b e
  have hs : component a = component b := by
    ext q
    constructor
    · rintro ⟨p⟩
      exact ⟨Walk.snoc p e⟩
    · rintro ⟨p⟩
      exact ⟨Walk.snoc p (symm e)⟩
  have hr : root a = root b := choose_of_equal_sets (hn a) (hn b) hs
  let p : Walk adj (root a) b := Walk.snoc (stem a) e
  let q : Walk adj (root b) b := hr ▸ p
  calc
    gain m (stem b) = gain m q := gain_path_independent symm m hrev hclosed _ _
    _ = gain m p := gain_transport_source m hr p
    _ = gain m (stem a) * m e := rfl

/-- Edge relations telescope along every finite walk. -/
theorem potential_along (m : ∀ {a b}, adj a b → G) (P : V → G)
    (hP : ∀ {a b} (e : adj a b), P b = P a * m e)
    {a b : V} (p : Walk adj a b) : P b = P a * gain m p := by
  induction p with
  | nil => simp [gain]
  | snoc p e ih => rw [hP e, ih, gain, mul_assoc]

/-- A unit-valued modular reduction can be supplied as a group homomorphism
on the group of gains. Injectivity within a component follows from actual
detection of the gain of each walk with distinct endpoints. -/
theorem separates_after_reduction {H : Type*} [Group H]
    (φ : G →* H) (m : ∀ {a b}, adj a b → G) (P : V → G)
    (hP : ∀ {a b} (e : adj a b), P b = P a * m e)
    (hsep : ∀ {a b} (p : Walk adj a b), a ≠ b → φ (gain m p) ≠ 1)
    {a b : V} (p : Walk adj a b) (he : φ (P a) = φ (P b)) : a = b := by
  by_contra hne
  apply hsep p hne
  rw [potential_along m P hP p, map_mul] at he
  exact mul_left_cancel (show φ (P a) * φ (gain m p) = φ (P a) * 1 from by
    simpa only [mul_one] using he.symm)

end Group

section Rational

def ratUnits (m : ∀ {a b}, adj a b → ℚ)
    (hn : ∀ {a b} (e : adj a b), m e ≠ 0) {a b : V} (e : adj a b) : ℚˣ :=
  Units.mk0 (m e) (hn e)

/-- Signed nonzero rational gains require no positivity assumption.
The closed-walk condition is written using their exact lift into units. -/
theorem exists_signed_rational_potential (symm : ∀ {a b}, adj a b → adj b a)
    (m : ∀ {a b}, adj a b → ℚ) (hn : ∀ {a b} (e : adj a b), m e ≠ 0)
    (hrev : ∀ {a b} (e : adj a b), m (symm e) = (m e)⁻¹)
    (hclosed : ∀ a (p : Walk adj a a), gain (fun {i j} (e : adj i j) => ratUnits (adj := adj) m hn e) p = 1) :
    ∃ P : V → ℚ, (∀ a, P a ≠ 0) ∧ ∀ {a b} (e : adj a b), P b = P a * m e := by
  have hr : ∀ {a b} (e : adj a b), ratUnits (adj := adj) m hn (symm e) = (ratUnits (adj := adj) m hn e)⁻¹ := by
    intro a b e
    apply Units.ext
    simpa [ratUnits] using hrev e
  obtain ⟨P,hP⟩ := exists_potential symm (fun {i j} (e : adj i j) => ratUnits (adj := adj) m hn e) hr hclosed
  refine ⟨fun a => (P a : ℚ), fun a => Units.ne_zero (P a), ?_⟩
  intro a b e
  exact congrArg (fun t : ℚˣ => (t : ℚ)) (hP e)

end Rational

#print axioms gain_path_independent
#print axioms exists_potential
#print axioms exists_signed_rational_potential
#print axioms separates_after_reduction

end DensePrime.GainPaths
