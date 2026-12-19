import r78_sound_fastlist

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

/-- Fixed-modulus inverse and capped-score columns, packed as exact naturals.
`r78_packTabCheck` checks their values against the original table. -/
structure R78PackedTable where
  inv : Nat
  sc : Nat

def r78_unpack (code w i : Nat) : Nat := (code >>> (w*i)) % (2^w)

def r78_packTabCheck (t : Tab) (z : R78PackedTable) (lo len : Nat) : Bool :=
  (List.range' lo len).all fun a =>
    (r78_unpack z.inv 9 a == at0 t.iv a) && (r78_unpack z.sc 2 a == min 2 (at0 t.sc a))

theorem r78_packTabCheck_spec (t : Tab) (z : R78PackedTable) {lo len a : Nat}
    (h : r78_packTabCheck t z lo len = true) (ha : lo ≤ a ∧ a < lo+len) :
    r78_unpack z.inv 9 a = at0 t.iv a ∧ r78_unpack z.sc 2 a = min 2 (at0 t.sc a) := by
  unfold r78_packTabCheck at h
  have he := List.all_eq_true.mp h a (List.mem_range'.mpr ⟨a-lo,by omega,by omega⟩)
  simpa only [Bool.and_eq_true,beq_iff_eq] using he

def r78_packPair (d : Nat) (z : R78PackedTable) (a b : Nat) : Nat :=
  if a == b then 0 else r78_unpack z.sc 2 ((max a b)*r78_unpack z.inv 9 (min a b)%d)

theorem r78_packPair_eq (t : Tab) (z : R78PackedTable)
    (hz : ∀ a < t.d, r78_unpack z.inv 9 a = at0 t.iv a ∧ r78_unpack z.sc 2 a = min 2 (at0 t.sc a))
    {a b : Nat} (ha : a < t.d) : r78_packPair t.d z a b = r78_valPair t a b := by
  have hmin := lt_of_le_of_lt (min_le_left a b) ha
  have hd := Nat.zero_lt_of_lt ha
  have hsc := (hz _ (Nat.mod_lt ((max a b)*at0 t.iv (min a b)) hd)).2
  by_cases h : a=b
  · simp [r78_packPair,r78_valPair,h]
  · have hab : (a == b) = false := by simpa using h
    simpa [r78_packPair,r78_valPair,h,hab,(hz _ hmin).1] using hsc

def r78_packCross (d : Nat) (z : R78PackedTable) (xs : List Nat) (y : Nat) : Nat :=
  (xs.map fun a => r78_packPair d z a y).sum

theorem r78_packCross_eq (t : Tab) (z : R78PackedTable)
    (hz : ∀ a < t.d, r78_unpack z.inv 9 a = at0 t.iv a ∧ r78_unpack z.sc 2 a = min 2 (at0 t.sc a))
    (xs : List Nat) (hr : ∀ a ∈ xs, a<t.d) (hn : xs.Nodup) (y : Nat) :
    r78_packCross t.d z xs y = r78_cross t xs.toFinset y := by
  unfold r78_packCross r78_cross
  rw [← r78_sum_list_eq _ _ hn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  exact r78_packPair_eq t z hz (hr a ha)

/-- Kernel evaluation of only booleans and machine-independent natural arithmetic
per residue; proof of table fidelity and the node-shape checks are separate. -/
def r78_packExcept (d : Nat) (z : R78PackedTable) (l : ScalarNode) (P lo len : Nat) : Bool :=
  let ys := l.ys ++ l.children.map Prod.fst
  (List.range' lo len).all fun y =>
    l.vs.contains y || ys.contains y || decide (r78_packCross d z l.vs y ≤ P)

theorem r78_packExcept_spec (t : Tab) (z : R78PackedTable)
    (hz : ∀ a < t.d, r78_unpack z.inv 9 a = at0 t.iv a ∧ r78_unpack z.sc 2 a = min 2 (at0 t.sc a))
    (l : ScalarNode) (hr : ∀ a ∈ l.vs, a<t.d) (hn : l.vs.Nodup)
    {P lo len y : Nat} (hy : lo ≤ y ∧ y < lo+len)
    (h : r78_packExcept t.d z l P lo len = true)
    (hout : y ∉ l.vs.toFinset) (hs : P < r78_cross t l.vs.toFinset y) :
    y ∈ l.ys ∨ y ∈ l.children.map Prod.fst := by
  unfold r78_packExcept at h
  have he := List.all_eq_true.mp h y (List.mem_range'.mpr ⟨y-lo,by omega,by omega⟩)
  simp only [Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq,List.mem_append] at he
  rcases he with (hf | ht) | hl
  · exact (hout (List.mem_toFinset.mpr hf)).elim
  · exact ht
  · rw [r78_packCross_eq t z hz l.vs hr hn] at hl
    exact (not_le_of_gt hs hl).elim

end SunDistinctPowers.EightLocal.R78
