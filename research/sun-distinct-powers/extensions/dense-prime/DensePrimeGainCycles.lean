import DensePrimeGainPaths
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-! Short closed walks suffice for the gain-one condition. A walk's
loop-erasure is obtained by deleting the suffix from the first repeated
endpoint in the currently simple prefix. Its length is at most the number
of vertices. The theorem does not require graph symmetry or simplicity;
in the presence of self-loops the hypothesis includes length one. -/
namespace DensePrime.GainCycles

open DensePrime.GainPaths

variable {V G : Type*} {adj : V → V → Prop}

def length {a b : V} : Walk adj a b → Nat
  | .nil _ => 0
  | .snoc p _ => length p + 1

def vertices {a b : V} : Walk adj a b → List V
  | .nil _ => [a]
  | .snoc p _ => b :: vertices p

theorem vertices_length {a b : V} (p : Walk adj a b) :
    (vertices p).length = length p + 1 := by
  induction p with
  | nil => rfl
  | snoc p e ih => simp only [vertices, length, List.length_cons, ih, Nat.succ_eq_add_one]

theorem start_mem {a b : V} (p : Walk adj a b) : a ∈ vertices p := by
  induction p with
  | nil => simp [vertices]
  | snoc p e ih => exact List.mem_cons_of_mem _ ih

section Group

variable [Group G]

/-- Cutting a simple prefix at a visited vertex leaves another simple prefix.
The original gain and length split at that cut, in the original order. -/
private theorem split_at_vertex (m : ∀ {a b}, adj a b → G)
    {a b x : V} (p : Walk adj a b) (hx : x ∈ vertices p) (hd : (vertices p).Nodup) :
    ∃ q : Walk adj a x, ∃ r : Walk adj x b,
      (vertices q).Nodup ∧ length p = length q + length r ∧
        gain m p = gain m q * gain m r := by
  classical
  induction p with
  | nil =>
    have h : x = a := by simpa [vertices] using hx
    subst x
    exact ⟨.nil a, .nil a, by simp [vertices], rfl, by simp [gain]⟩
  | @snoc b c p e ih =>
    change x ∈ c :: vertices p at hx
    change (c :: vertices p).Nodup at hd
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨.snoc p e, .nil _, hd, by simp [length], by simp [gain]⟩
    · obtain ⟨q,r,hq,hl,hg⟩ := ih hx (List.nodup_cons.mp hd).2
      refine ⟨q, .snoc r e, hq, ?_, ?_⟩
      · simp only [length, hl, Nat.add_assoc]
      · simp only [gain, hg, mul_assoc]

private theorem short_simple [Fintype V] {a b : V} (p : Walk adj a b)
    (hd : (vertices p).Nodup) : length p + 1 ≤ Fintype.card V := by
  classical
  calc
    length p + 1 = (vertices p).length := (vertices_length p).symm
    _ = (vertices p).toFinset.card := (List.toFinset_card_of_nodup hd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Loop erasure preserves gain if every short closed walk has unit gain. -/
theorem erase_loops [Fintype V] (m : ∀ {a b}, adj a b → G)
    (hshort : ∀ a (p : Walk adj a a), length p ≤ Fintype.card V → gain m p = 1)
    {a b : V} (p : Walk adj a b) :
    ∃ q : Walk adj a b, (vertices q).Nodup ∧ gain m p = gain m q := by
  classical
  induction p with
  | nil => exact ⟨.nil a, by simp [vertices], rfl⟩
  | @snoc b c p e ih =>
    obtain ⟨q,hq,hgain⟩ := ih
    by_cases hmem : c ∈ vertices q
    · obtain ⟨s,t,hs,hl,hg⟩ := split_at_vertex m q hmem hq
      let loop : Walk adj c c := .snoc t e
      have hlen := short_simple q hq
      have hloop : length loop ≤ Fintype.card V := by
        change length t + 1 ≤ Fintype.card V
        omega
      refine ⟨s, hs, ?_⟩
      calc
        gain m (.snoc p e) = (gain m s * gain m t) * m e := by
          simp only [gain, hgain, hg]
        _ = gain m s * gain m loop := by simp only [loop, gain, mul_assoc]
        _ = gain m s := by rw [hshort c loop hloop, mul_one]
    · exact ⟨.snoc q e, List.nodup_cons.mpr ⟨hmem,hq⟩, by simp only [gain, hgain]⟩

private theorem simple_closed_gain (m : ∀ {a b}, adj a b → G) {a b : V}
    (q : Walk adj a b) (he : a = b) (hq : (vertices q).Nodup) : gain m q = 1 := by
  cases q with
  | nil => rfl
  | snoc q e =>
    have hn := (List.nodup_cons.mp hq).1
    exact (hn (he ▸ start_mem q)).elim

/-- For a finite graph, checking all walks of length at most the vertex count
that close at their start suffices. In particular the hypothesis is valid
for a finite simple symmetric graph, with reversals already included. -/
theorem all_closed_gain_one [Fintype V] (m : ∀ {a b}, adj a b → G)
    (hshort : ∀ a (p : Walk adj a a), length p ≤ Fintype.card V → gain m p = 1)
    (a : V) (p : Walk adj a a) : gain m p = 1 := by
  obtain ⟨q,hq,hgain⟩ := erase_loops m hshort p
  exact hgain.trans (simple_closed_gain m q rfl hq)

/-- Integrate a finite symmetric gain graph using only the bounded closed
walk checks, without any assumption about longer walks. -/
theorem exists_potential_of_short_checks [Fintype V]
    (symm : ∀ {a b}, adj a b → adj b a) (m : ∀ {a b}, adj a b → G)
    (hrev : ∀ {a b} (e : adj a b), m (symm e) = (m e)⁻¹)
    (hshort : ∀ a (p : Walk adj a a), length p ≤ Fintype.card V → gain m p = 1) :
    ∃ P : V → G, ∀ {a b} (e : adj a b), P b = P a * m e :=
  exists_potential symm m hrev (all_closed_gain_one m hshort)

end Group

#print axioms erase_loops
#print axioms all_closed_gain_one
#print axioms exists_potential_of_short_checks

end DensePrime.GainCycles
