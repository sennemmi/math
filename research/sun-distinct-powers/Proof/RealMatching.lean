import Mathlib.Data.List.Sort
import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace SunDistinctPowers.RealMatching

/-- A true position is an aligned opposite-sign pair; false is a singleton.
Each constructor removes a tile whose signs are to be dealt with together. -/
inductive Tileable : List Bool → Prop
  | nil : Tileable []
  | g {xs} : Tileable xs → Tileable (false :: xs)
  | bg {xs} : Tileable xs → Tileable (true :: false :: xs)
  | gb {xs} : Tileable xs → Tileable (false :: true :: xs)
  | bb {xs} : Tileable xs → Tileable (true :: true :: xs)
  | bbb {xs} : Tileable xs → Tileable (true :: true :: true :: xs)
  | bgb {xs} : Tileable xs → Tileable (true :: false :: true :: xs)

/-- The lone bad pair is the only possible untileable pattern. -/
theorem tileable_of_ne (xs : List Bool) (h : xs ≠ [true]) : Tileable xs := by
  cases xs with
  | nil => exact .nil
  | cons g ys =>
    cases g with
    | false =>
      by_cases hy : ys = [true]
      · subst ys
        exact .gb .nil
      · exact .g (tileable_of_ne ys hy)
    | true =>
      cases ys with
      | nil => exact (h rfl).elim
      | cons g zs =>
        by_cases hz : zs = [true]
        · subst zs
          cases g
          · exact .bgb .nil
          · exact .bbb .nil
        · cases g
          · exact .bg (tileable_of_ne zs hz)
          · exact .bb (tileable_of_ne zs hz)
termination_by xs.length

/-- Equality of products of aligned positive, nondecreasing magnitudes
forces both coordinates to coincide. -/
theorem aligned_mul_eq {a b c d : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hab : a ≤ b) (hcd : c ≤ d) (h : a*c = b*d) : a=b ∧ c=d := by
  have hd : 0 < d := lt_of_lt_of_le hc hcd
  have h₁ := mul_le_mul_of_nonneg_left hcd ha.le
  have h₂ := mul_le_mul_of_nonneg_right hab hd.le
  constructor
  · by_contra hn
    have hh := mul_lt_mul_of_pos_right (lt_of_le_of_ne hab hn) hd
    linarith
  · by_contra hn
    have hh := mul_lt_mul_of_pos_left (lt_of_le_of_ne hcd hn) ha
    linarith

#print axioms tileable_of_ne
#print axioms aligned_mul_eq

end SunDistinctPowers.RealMatching

namespace SunDistinctPowers.RealMatching

/-- For a tile, all other products are fixed. The two products u,v come
from one opposite-sign pair of weights; reversing the assignment negates
both of them (up to their order). At most one fixed product has their
magnitudes. Hence one orientation is collision-free. -/
theorem choose_flip (A : Set ℝ) (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : |u| ≠ |v|)
    (hA : ∀ x ∈ A, ∀ y ∈ A,
      (|x|=|u| ∨ |x|=|v|) → (|y|=|u| ∨ |y|=|v|) → x=y) :
    ∃ e : ℝ, (e=1 ∨ e= -1) ∧ e*u ∉ A ∧ e*v ∉ A ∧ e*u ≠ e*v := by
  have huv' : u ≠ v := fun h => huv (congrArg abs h)
  by_cases h : u ∈ A ∨ v ∈ A
  · refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩
    · rw [neg_one_mul]
      intro hn
      rcases h with hx | hx
      · have he := hA u hx (-u) hn (Or.inl rfl) (Or.inl (abs_neg u))
        exact hu (by linarith)
      · have he := hA v hx (-u) hn (Or.inr rfl) (Or.inl (abs_neg u))
        exact huv (by simpa using (congrArg abs he).symm)
    · rw [neg_one_mul]
      intro hn
      rcases h with hx | hx
      · have he := hA u hx (-v) hn (Or.inl rfl) (Or.inr (abs_neg v))
        exact huv (by simpa using congrArg abs he)
      · have he := hA v hx (-v) hn (Or.inr rfl) (Or.inr (abs_neg v))
        exact hv (by linarith)
    · simpa using huv'
  · push_neg at h
    exact ⟨1, Or.inl rfl, by simpa using h.1, by simpa using h.2, by simpa using huv'⟩

#print axioms choose_flip
end SunDistinctPowers.RealMatching

namespace SunDistinctPowers.RealMatching

/-- Sorting keeps every label exactly once, even when the sort key repeats. -/
theorem monotone_permutation {n : ℕ} {K : Type*} [LinearOrder K] (key : Fin n → K) :
    ∃ σ : Equiv.Perm (Fin n), Monotone (fun i => key (σ i)) := by
  classical
  let r : Fin n → Fin n → Prop := fun a b => key a ≤ key b
  letI : Std.Total r := ⟨fun a b => le_total (key a) (key b)⟩
  letI : IsTrans (Fin n) r := ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩
  let L := List.insertionSort r (List.finRange n)
  have hp : L.Perm (List.finRange n) := List.perm_insertionSort r _
  have hlen : L.length = n := hp.length_eq.trans List.length_finRange
  have hN : L.Nodup := hp.nodup_iff.mpr (List.nodup_finRange n)
  let f : Fin n → Fin n := fun i => L.get (Fin.cast hlen.symm i)
  have hI : Function.Injective f :=
    hN.injective_get.comp (Fin.cast_injective hlen.symm)
  refine ⟨Equiv.ofBijective f ⟨hI, Finite.surjective_of_injective hI⟩, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij'
  · exact le_rfl
  · have hs : L.Pairwise r := List.pairwise_insertionSort r _
    exact List.pairwise_iff_get.mp hs _ _ hij'

#print axioms monotone_permutation

end SunDistinctPowers.RealMatching


namespace SunDistinctPowers.RealMatching

/-- In the infinite-order argument the absolute slopes may repeat;
strictness comes entirely from increasing positive weights. -/
theorem absolute_slopes_assign {n : ℕ} {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (w q : Fin n → K) (hw : StrictMono w) (hwpos : ∀ i, 0 < w i)
    (hq : ∀ i, q i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => w i * q (σ i)) := by
  obtain ⟨σ, hs⟩ := monotone_permutation (fun i => |q i|)
  have hm : StrictMono (fun i => w i * |q (σ i)|) := by
    intro i j hij
    exact (mul_lt_mul_of_pos_right (hw hij) (abs_pos.mpr (hq (σ i)))).trans_le
      (mul_le_mul_of_nonneg_left (hs hij.le) (hwpos j).le)
  refine ⟨σ, fun i j he => hm.injective ?_⟩
  simpa only [abs_mul, abs_of_pos (hwpos i), abs_of_pos (hwpos j)] using congrArg abs he

#print axioms absolute_slopes_assign
end SunDistinctPowers.RealMatching

namespace SunDistinctPowers.RealMatching

/-- In the absence of magnitude ties in the weights, sorting both lists
already solves the matching problem; this covers the evaluation at a
sufficiently large real argument in the f=0 branch. -/
theorem matching_of_distinct_weight_magnitudes {n : ℕ}
    (a b : Fin n → ℝ) (ha : Function.Injective (fun i => |a i|))
    (hb : ∀ i, b i ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => a i * b (σ i)) := by
  obtain ⟨α,hα⟩ := monotone_permutation (fun i => |a i|)
  obtain ⟨β,hβ⟩ := monotone_permutation (fun i => |b i|)
  have hα' : StrictMono (fun i => |a (α i)|) := by
    intro i j hij
    apply lt_of_le_of_ne (hα hij.le)
    intro h
    exact (ne_of_lt hij) (α.injective (ha h))
  have hp : StrictMono (fun i => |a (α i)| * |b (β i)|) := by
    intro i j hij
    exact (mul_lt_mul_of_pos_right (hα' hij) (abs_pos.mpr (hb (β i)))).trans_le
      (mul_le_mul_of_nonneg_left (hβ hij.le) (abs_nonneg _))
  refine ⟨α.symm.trans β, ?_⟩
  intro i j he
  apply α.symm.injective
  apply hp.injective
  simpa [abs_mul] using congrArg abs he

#print axioms matching_of_distinct_weight_magnitudes
end SunDistinctPowers.RealMatching
