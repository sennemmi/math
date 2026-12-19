import r78_sound_score
import r78_sound_table

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

/-- Interpret a stream of numeric suffix cutoffs. The list of tail weights
is recomputed locally, not inferred by running a search. -/
def r78_suffixOK {V : Type*} [DecidableEq V] (s : V → Nat)
    (base q T : Nat) (picks : List V) : List V → List Nat → Bool
  | [], [] => true
  | y::ys, p::ps =>
      (decide (base+s y+(q-1)*p+∑ z ∈ ys.toFinset, (s z-p) < T) ||
        decide (y∈picks)) && r78_suffixOK s base q T picks ys ps
  | _,_ => false

private theorem r78_first_score {V : Type*} [DecidableEq V] (s : V → Nat)
    (B : Finset V) (base q T : Nat) (hcard : B.card=q)
    (hlarge : T≤base+∑ x∈B, s x) (hbase : base<T)
    (picks : List V) :
    ∀ (E : List V) (P : List Nat), r78_suffixOK s base q T picks E P = true →
      (∀ x∈ B, 0<s x → x∈E) → ∃ x∈B, x∈picks := by
  intro E
  induction E with
  | nil =>
    intro P _ hcover
    have hz : (∑ x ∈ B, s x)=0 := by
      apply Finset.sum_eq_zero
      intro x hx
      by_contra! hh
      exact List.not_mem_nil (hcover x hx (Nat.pos_of_ne_zero hh))
    omega
  | cons y E ih =>
    intro P hok hcover
    cases P with
    | nil => simp [r78_suffixOK] at hok
    | cons p P =>
      simp only [r78_suffixOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hok
      by_cases hy : y∈B
      · refine ⟨y,hy,?_⟩
        rcases hok.1 with hsmall | hpick
        · exfalso
          have hq : 0<q := by rw [←hcard]; exact Finset.card_pos.mpr ⟨y,hy⟩
          have hcut := r78_sum_cut_pivot s B E.toFinset y hy p (q-1) (by omega)
            (fun x hx hs => by
              have hx' := Finset.mem_erase.mp hx
              have hh := hcover x hx'.2 (by omega)
              exact List.mem_toFinset.mpr ((List.mem_cons.mp hh).resolve_left hx'.1))
          omega
        · exact hpick
      · apply ih P hok.2
        intro x hx hs
        exact (List.mem_cons.mp (hcover x hx hs)).resolve_left (by intro h; exact hy (h ▸ hx))

/-- A high score implies at least one externally listed successor. Core
and exterior scores here are already reweighted to at most two per pair,
so the exterior budget needs no forest proof. -/
theorem r78_local_step {V : Type*} [DecidableEq V] (s : V → V → Nat)
    (hs : ∀ x y, s x y=s y x) (hdiag : ∀ x, s x x=0)
    (hc : ∀ x y, s x y≤2) {A B : Finset V} (hAB : A⊆B)
    (b c q T : Nat) (hq : (B \ A).card=q) (hin : directedScore s A≤2*b)
    (hlarge : 2*T≤directedScore s B+2*c)
    (hbase : b+q*(q-1)+c<T) (ys picks : List V) (ps : List Nat)
    (hcover : ∀ y∈B\A, 0<(∑ a∈A, s a y) → y∈ys)
    (hOK : r78_suffixOK (fun y => ∑ a∈A, s a y) (b+q*(q-1)+c) q T picks ys ps = true) :
    ∃ y∈B\A, y∈picks := by
  have hout := directedScore_le s hdiag (b:=B\A) (C:=2)
    (fun i _ j _ _ => hc i j)
  have hd := directedScore_union s hs (Finset.disjoint_sdiff : Disjoint A (B\A))
  rw [Finset.union_sdiff_of_subset hAB] at hd
  rw [hq] at hout
  have htop : T≤b+q*(q-1)+c+∑ y∈B\A, ∑ a∈A, s a y := by omega
  exact r78_first_score (fun y => ∑ a∈A,s a y) (B\A) _ _ _ hq htop hbase picks ys ps hOK hcover

end SunDistinctPowers.EightLocal.R78
