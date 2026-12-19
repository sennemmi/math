import EightMultisetNormalize
import EightProjectionMatching

namespace SunDistinctPowers.EightLocal.R78Projection

/-- One fixed labelled permutation, not a search. Membership and erasure
verify the index permutation; the occupied product list tests injectivity. -/
def witnessCheck (d : ℕ) (v : ℕ → ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, cols, _, a => cols.isEmpty && a.isEmpty
  | n+1, i, cols, used, j::a =>
    let q := (i * v j) % d
    cols.contains j && (!used.contains q &&
      witnessCheck d v n (i+1) (cols.erase j) (q::used) a)
  | _+1, _, _, _, [] => false

theorem witnessCheck_sound (d : ℕ) (v : ℕ → ℕ)
    {n i : ℕ} {cols used a : List ℕ}
    (h : witnessCheck d v n i cols used a = true) :
    matchSearch d v n i cols used = true := by
  induction n generalizing i cols used a with
  | zero =>
    change (cols.isEmpty && a.isEmpty) = true at h
    simp only [Bool.and_eq_true] at h
    exact h.1
  | succ n ih =>
    cases a with
    | nil => simp [witnessCheck] at h
    | cons j a =>
      change (cols.contains j && (!used.contains ((i * v j) % d) &&
        witnessCheck d v n (i+1) (cols.erase j)
          (((i * v j) % d)::used) a)) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hj, hnew, htail⟩ := h
      change (cols.any fun k => !used.contains ((i * v k) % d) &&
        matchSearch d v n (i+1) (cols.erase k) (((i * v k) % d)::used)) = true
      refine List.any_eq_true.mpr ⟨j, ?_, ?_⟩
      · simpa only [List.contains_eq_mem] using hj
      · simp only [Bool.and_eq_true]
        exact ⟨hnew, ih htail⟩

def tails (p : ℕ) : ℕ → ℕ → List ℕ → List (List ℕ)
  | 0, _, pre => [pre.reverse]
  | n+1, low, pre =>
    (List.range' low (p-low)).flatMap (fun a => tails p n a (a::pre))

private theorem flatMap_all_eq {α β : Type} (xs : List α)
    (g : α → List β) (f : β → Bool) :
    (xs.flatMap g).all f = xs.all (fun x => (g x).all f) := by
  have app (l r : List β) : (l ++ r).all f = (l.all f && r.all f) := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [ih, Bool.and_assoc]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap, app, ih]

theorem tails_all_eq (p n low : ℕ) (pre : List ℕ) (f : List ℕ → Bool) :
    (tails p n low pre).all f = checkTails p n low pre f := by
  induction n generalizing low pre with
  | zero => simp [tails, checkTails]
  | succ n ih => simp [tails, checkTails, flatMap_all_eq, ih]

def checkRows (m p : ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | row::rows, witness::rest =>
    witnessCheck p (fun i => row[i]!) m 1 (List.range m) [] witness &&
      checkRows m p rows rest
  | _, _ => false

theorem checkRows_sound {m p : ℕ} {rows ws : List (List ℕ)}
    (h : checkRows m p rows ws = true) :
    rows.all (normalizedMatchingCheck m p) = true := by
  induction rows generalizing ws with
  | nil => rfl
  | cons row rows ih =>
    cases ws with
    | nil => simp [checkRows] at h
    | cons w ws =>
      change (witnessCheck p (fun i => row[i]!) m 1 (List.range m) [] w &&
        checkRows m p rows ws) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hr, ht⟩ := h
      change (normalizedMatchingCheck m p row &&
        rows.all (normalizedMatchingCheck m p)) = true
      simp only [Bool.and_eq_true]
      exact ⟨witnessCheck_sound _ _ hr, ih ht⟩

theorem checkTails_of_rows {m p n low : ℕ} {pre : List ℕ} {ws : List (List ℕ)}
    (h : checkRows m p (tails p n low pre) ws = true) :
    checkTails p n low pre (normalizedMatchingCheck m p) = true :=
  (tails_all_eq p n low pre _).symm.trans (checkRows_sound h)

theorem checkTails_of_children {p n low : ℕ} {pre : List ℕ}
    {f : List ℕ → Bool}
    (h : ∀ a : ℕ, low ≤ a → a < p →
      checkTails p n a (a::pre) f = true) :
    checkTails p (n+1) low pre f = true := by
  change (List.range' low (p-low)).all
    (fun a => checkTails p n a (a::pre) f) = true
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.mem_range'.mp ha
  simp only [one_mul,mul_one] at *
  exact h _ (by omega) (by omega)

end SunDistinctPowers.EightLocal.R78Projection
