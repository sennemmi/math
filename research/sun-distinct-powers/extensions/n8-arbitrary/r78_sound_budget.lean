import EightSeedAllPairs
import EightSeedFewMax

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

/-- A numerical top-q upper bound does not require formal verification of a
sorting algorithm: any proposed cutoff is safe. -/
theorem r78_sum_cut_le {V : Type*} [DecidableEq V] (s : V → Nat)
    (B E : Finset V) (P q : Nat) (hcard : B.card ≤ q)
    (hpos : ∀ x ∈ B, P < s x → x ∈ E) :
    (∑ x ∈ B, s x) ≤ q*P + ∑ x ∈ E, (s x - P) := by
  have hp : B.filter (fun x => P < s x) ⊆ E :=
    fun x hx => hpos x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
  calc
    _ ≤ ∑ x ∈ B, (P + (s x-P)) := Finset.sum_le_sum (fun x _ => by omega)
    _ = B.card*P + ∑ x ∈ B, (s x-P) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = B.card*P + ∑ x ∈ B.filter (fun x => P<s x), (s x-P) := by
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      split <;> omega
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right P hcard)
      (Finset.sum_le_sum_of_subset_of_nonneg hp (by intros; positivity))

/-- Three independent bounds can be conjoined for the same selected
first pivot, without assuming that their score orderings coincide. -/
theorem r78_sum_cut_pivot {V : Type*} [DecidableEq V] (s : V → Nat)
    (B E : Finset V) (j : V) (hj : j ∈ B) (P q : Nat)
    (hcard : B.card ≤ q+1)
    (hpos : ∀ x ∈ B.erase j, P < s x → x ∈ E) :
    (∑ x ∈ B, s x) ≤ s j + (q*P + ∑ x ∈ E, (s x-P)) := by
  have hc : (B.erase j).card ≤ q := by rw [Finset.card_erase_of_mem hj]; omega
  have h := r78_sum_cut_le s (B.erase j) E P q hc hpos
  have hsum : s j + (∑ x ∈ B.erase j, s x) = ∑ x ∈ B, s x := by
    have hn : j ∉ B.erase j := by simp
    rw [← Finset.sum_insert hn,Finset.insert_erase hj]
  omega

theorem r78_split_bound {V : Type*} [DecidableEq V] (s : V → V → Nat)
    (hs : ∀ i j, s i j = s j i) {A B : Finset V} (hAB : A ⊆ B)
    {h x o T : Nat} (hin : directedScore s A ≤ 2*h)
    (hout : directedScore s (B \ A) ≤ 2*o)
    (hcross : (∑ j ∈ B \ A, ∑ i ∈ A, s i j) ≤ x)
    (hT : 2*T ≤ directedScore s B) :
    T ≤ h+x+o := by
  have hb := directedScore_union s hs (Finset.disjoint_sdiff : Disjoint A (B \ A))
  rw [Finset.union_sdiff_of_subset hAB] at hb
  omega

theorem r78_directed_add {V : Type*} [DecidableEq V] (s u : V → V → Nat)
    (A : Finset V) (lam : Nat) :
    directedScore (fun i j => s i j + lam*u i j) A =
      directedScore s A + lam*directedScore u A := by
  simp only [directedScore,Finset.sum_add_distrib,Finset.mul_sum]

theorem r78_reweight {V : Type*} [DecidableEq V] (s u : V → V → Nat)
    (A : Finset V) (lam : Nat)
    (h : ∀ i ∈ A, ∀ j ∈ A, lam*u i j ≤ s i j) :
    directedScore s A =
      directedScore (fun i j => s i j - lam*u i j) A + lam*directedScore u A := by
  rw [← r78_directed_add]
  unfold directedScore
  exact Finset.sum_congr rfl (fun i hi =>
    Finset.sum_congr rfl (fun j hj => by
      exact (Nat.sub_add_cancel (h i hi j hj)).symm))

theorem r78_reduced_budget {V : Type*} [DecidableEq V] (s u : V → V → Nat)
    (A : Finset V) (lam c : Nat)
    (h : ∀ i ∈ A, ∀ j ∈ A, lam*u i j ≤ s i j)
    (hD : directedScore u A ≤ 2*c) {T : Nat}
    (hs : 2*T ≤ directedScore s A) :
    2*T ≤ directedScore (fun i j => s i j-lam*u i j) A + 2*(lam*c) := by
  rw [r78_reweight s u A lam h] at hs
  have hh := Nat.mul_le_mul_left lam hD
  rw [show lam*(2*c) = 2*(lam*c) by ring] at hh
  omega

theorem r78_row_score {m d : Nat} (hd : 1 < d) (hm : m < d.minFac)
    (f : Fin m → (ZMod d)ˣ) (i j : Fin m) :
    SeedChecker.rowFibreListScore m d (f i : ZMod d).val (f j : ZMod d).val =
      pairScore (residueCell f) i j :=
  SeedChecker.rowFibreListScore_eq_pairScore_all hd hm f i j

end SunDistinctPowers.EightLocal.R78
