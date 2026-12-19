import Mathlib

namespace SunDistinctPowers.EightLocal

/-- Short-circuit exact matching search. Every consumed entry is a
labelled column. Carrying only the occupied residues makes the
certificate independent of primality and independent of solver code. -/
def matchSearch (d : ℕ) (v : ℕ → ℕ) : ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, cols, _ => cols.isEmpty
  | n+1, i, cols, used =>
    cols.any fun j =>
      let q := (i * v j) % d
      !used.contains q && matchSearch d v n (i+1) (cols.erase j) (q::used)

def products (d : ℕ) (v : ℕ → ℕ) (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | j::js => (i * v j) % d :: products d v (i+1) js

theorem matchSearch_sound (d : ℕ) (v : ℕ → ℕ) {n i : ℕ} {cols used : List ℕ}
    (h : matchSearch d v n i cols used = true) :
    ∃ a : List ℕ, a.Perm cols ∧ (products d v i a).Nodup ∧
      List.Disjoint (products d v i a) used := by
  induction n generalizing i cols used with
  | zero =>
    have hc : cols = [] := by simpa [matchSearch] using h
    subst cols
    exact ⟨[],List.Perm.nil,by simp [products],by simp [products]⟩
  | succ n ih =>
    simp only [matchSearch,List.any_eq_true] at h
    obtain ⟨j,hj,h⟩ := h
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    obtain ⟨hn,hh⟩ := h
    obtain ⟨a,ha,hN,hD⟩ := ih hh
    refine ⟨j::a,(ha.cons j).trans (List.perm_cons_erase hj).symm,?_⟩
    simp only [products,List.nodup_cons]
    have hSep := List.disjoint_left.mp hD
    refine ⟨⟨fun hx => hSep hx (by simp),hN⟩,?_⟩
    rw [List.disjoint_left]
    intro k hk
    rcases List.mem_cons.mp hk with he|he
    · simpa [he] using hn
    · intro hk
      exact hSep he (by simp [hk])

/-- Enumerate sorted tails only, with repetitions allowed. -/
def checkTails (d : ℕ) : ℕ → ℕ → List ℕ → (List ℕ → Bool) → Bool
  | 0, _, pre, f => f pre.reverse
  | n+1, low, pre, f =>
    (List.range' low (d-low)).all (fun a => checkTails d n a (a::pre) f)

theorem checkTails_sound {d n low : ℕ} {pre xs : List ℕ} {f : List ℕ → Bool}
    (hc : checkTails d n low pre f = true) (hn : xs.length = n)
    (hle : ∀ x ∈ xs, low ≤ x ∧ x < d)
    (hs : xs.Pairwise (· ≤ ·)) :
    f (pre.reverse ++ xs) = true := by
  induction n generalizing low pre xs with
  | zero =>
    have he : xs = [] := List.length_eq_zero_iff.mp hn
    simpa [checkTails,he] using hc
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      have hh := hle x (by simp)
      have hx : x ∈ List.range' low (d-low) := by
        exact List.mem_range'.mpr ⟨x-low,by omega,by omega⟩
      have hc' := List.all_eq_true.mp hc x hx
      have hs' := List.pairwise_cons.mp hs
      have hv := ih hc' (by simpa using hn)
        (fun x hx => ⟨hs'.1 x hx, (hle x (by simp [hx])).2⟩) hs'.2
      simpa [List.reverse_cons,List.append_assoc] using hv

def normalizedMatchingCheck (m d : ℕ) (cols : List ℕ) : Bool :=
  matchSearch d (fun i => cols[i]!) m 1 (List.range m) []

/-- If all sorted tails whose first entry is 1 are checked, every such
array has a valid weighted matching as an index permutation. -/
theorem matching_of_normalized_check {m d : ℕ} {x : Fin m → ℕ}
    (hc : normalizedMatchingCheck m d (List.ofFn x) = true) :
    ∃ σ : Equiv.Perm (Fin m),
      Function.Injective (fun i => ((i.val+1)*x (σ i)) % d) := by
  obtain ⟨a,ha,hN,_⟩ := matchSearch_sound d (fun i => (List.ofFn x)[i]!) hc
  have hlen : a.length = m := ha.length_eq.trans List.length_range
  have hlt (i : Fin m) : a[i.val]'(by rw [hlen]; exact i.isLt) < m :=
    List.mem_range.mp (ha.mem_iff.mp (List.getElem_mem _))
  let σ (i : Fin m) : Fin m := ⟨a[i.val]'(by rw [hlen]; exact i.isLt),hlt i⟩
  have hnodup : a.Nodup := ha.nodup_iff.mpr (List.nodup_range)
  have hi : Function.Injective σ := by
    intro i j he
    have hh := (List.nodup_iff_injective_get.mp hnodup)
      (show a.get (i.cast hlen.symm) = a.get (j.cast hlen.symm) from congrArg Fin.val he)
    exact Fin.ext (congrArg (fun t : Fin a.length => t.val) hh)
  let π := Equiv.ofBijective σ (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨hi,rfl⟩)
  refine ⟨π,?_⟩
  have hP (a : List ℕ) (i : ℕ) : (products d (fun j => (List.ofFn x)[j]!) i a).length = a.length := by
    induction a generalizing i with
    | nil => rfl
    | cons a as ih => simp only [products,List.length_cons,ih]
  have hProd (a : List ℕ) (i k : ℕ) (hk : k < a.length) :
      (products d (fun j => (List.ofFn x)[j]!) i a)[k]'(by rw [hP]; exact hk) =
      ((i+k)*(List.ofFn x)[a[k]]!) % d := by
    induction a generalizing i k with
    | nil => simp at hk
    | cons a as ih =>
      cases k with
      | zero => simp [products]
      | succ k =>
        simpa [products,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ih (i+1) k (by simpa using hk)
  intro i j h
  have hlen₂ : (products d (fun j => (List.ofFn x)[j]!) 1 a).length = m := (hP a 1).trans hlen
  have he (k : Fin m) :
      (products d (fun j => (List.ofFn x)[j]!) 1 a).get (k.cast hlen₂.symm) =
      ((k.val+1)*x (π k)) % d := by
    rw [List.get_eq_getElem,hProd]
    change ((1+k.val)*(List.ofFn x)[(σ k).val]!) % d = _
    rw [getElem!_pos _ _ (by simpa using (σ k).isLt)]
    simp [π,Nat.add_comm]
  have hh := List.nodup_iff_injective_get.mp hN ((he i).trans (h.trans (he j).symm))
  exact Fin.ext (congrArg (fun t : Fin ((products d (fun j => (List.ofFn x)[j]!) 1 a).length) => t.val) hh)

#print axioms matchSearch_sound
#print axioms checkTails_sound
#print axioms matching_of_normalized_check
end SunDistinctPowers.EightLocal
