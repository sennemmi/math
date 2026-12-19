import Mathlib.Tactic

/-! Two prescribed pairs in a random permutation: an explicit counting injection
for the non-neighbor conditioning hypothesis of finite_avoid. Nothing probabilistic
or about modular arithmetic is assumed. -/
namespace MPBypass.PermutationCoupling
variable {α : Type*} [DecidableEq α]
open scoped Classical

/-- Exchange two column labels of the permutation. -/
def exchange (π : Equiv.Perm α) (v c : α) := π.trans (Equiv.swap v c)
def pin (a c : α) (π : Equiv.Perm α) := exchange π (π a) c

private theorem exchange_self_apply {π : Equiv.Perm α} {a c : α}
    (h : π a = c) (v : α) : exchange π c v a = v := by
  simp [exchange,h]

private theorem pin_undo {π : Equiv.Perm α} {a c : α} (h : π a = c) (v : α) :
    pin a c (exchange π c v) = π := by
  unfold pin
  rw [exchange_self_apply h]
  ext i
  change Equiv.swap v c (Equiv.swap c v (π i)) = π i
  rw [Equiv.swap_comm v c]
  simp

/-- Forcing a disjoint pair cannot destroy a pair which was already true. -/
theorem preserve_edge {π : Equiv.Perm α} {a c r y : α} (h : π r=y)
    (hr : r≠a) (hy : y≠c) : pin a c π r=y := by
  have h1 : π r≠π a := fun e => hr (π.injective e)
  have h2 : π r≠c := h ▸ hy
  change Equiv.swap (π a) c (π r)=y
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Each nonneighbor may specify any set of pairs, including more than two. -/
def avoids (F : Set (Set (α × α))) (π : Equiv.Perm α) : Prop :=
  ∀ e ∈ F, ¬ ∀ z ∈ e, π z.1 = z.2

def disjointFrom (F : Set (Set (α × α))) (a c : α) : Prop :=
  ∀ e ∈ F, ∀ z ∈ e, z.1≠a ∧ z.2≠c

theorem avoids_of_pin {F : Set (Set (α × α))} {π : Equiv.Perm α} {a c : α}
    (h : disjointFrom F a c) (H : avoids F (pin a c π)) : avoids F π := by
  intro e he hall
  apply H e he
  intro z hz
  exact preserve_edge (hall z hz) (h e he z hz).1 (h e he z hz).2

variable [Fintype α]

/-- The mass of permutations realizing two prescribed distinct pairs WHILE avoiding
all disjoint bad events, times m(m−1), is at most the mass avoiding them.
This is the permutation-specific input missing from the abstract counting LLL. -/
theorem disjoint_two_pair_count {F : Set (Set (α × α))} {a b c d : α}
    (hcd : c ≠ d) (hu : disjointFrom F a c) (hv : disjointFrom F b d) :
    Fintype.card {π : Equiv.Perm α // avoids F π ∧ π a=c ∧ π b=d} *
      (Fintype.card α * Fintype.card {k : α // k≠c}) ≤
        Fintype.card {π : Equiv.Perm α // avoids F π} := by
  classical
  let P := {π : Equiv.Perm α // avoids F π ∧ π a=c ∧ π b=d}
  let Q := {π : Equiv.Perm α // avoids F π}
  let K := {k : α // k≠c}
  have firstfix (τ : P) (k : K) : exchange τ.1 d k.1 a=c := by
    change Equiv.swap d k.1 (τ.1 a)=c
    rw [τ.2.2.1,Equiv.swap_apply_of_ne_of_ne hcd (Ne.symm k.2)]
  let raw (t : P × (α × K)) :=
    exchange (exchange t.1.1 d t.2.2.1) c t.2.1
  have rec1 (t : P × (α × K)) :
      pin a c (raw t) = exchange t.1.1 d t.2.2.1 := pin_undo (firstfix ..) _
  have rec2 (t : P × (α × K)) :
      pin b d (pin a c (raw t)) = t.1.1 := by rw [rec1 t,pin_undo t.1.2.2.2]
  have key1 (t : P × (α × K)) : raw t a = t.2.1 := exchange_self_apply (firstfix ..) _
  have key2 (t : P × (α × K)) : pin a c (raw t) b = t.2.2.1 := by
    rw [rec1 t,exchange_self_apply t.1.2.2.2]
  let f (t : P × (α × K)) : Q := ⟨raw t, by
    apply avoids_of_pin hu
    apply avoids_of_pin hv
    rw [rec2 t]
    exact t.1.2.1⟩
  have hi : Function.Injective f := by
    intro s t heq
    have hraw : raw s = raw t := congrArg (fun q : Q => q.1) heq
    apply Prod.ext
    · apply Subtype.ext
      rw [←rec2 s,←rec2 t,hraw]
    · apply Prod.ext
      · rw [←key1 s,←key1 t,hraw]
      · apply Subtype.ext
        rw [←key2 s,←key2 t,hraw]
  simpa [P,Q,K,Fintype.card_prod] using Fintype.card_le_of_injective f hi

#print axioms preserve_edge
#print axioms disjoint_two_pair_count
end MPBypass.PermutationCoupling
