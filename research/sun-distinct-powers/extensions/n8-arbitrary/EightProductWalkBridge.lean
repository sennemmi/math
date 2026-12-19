import EightProductSeedChecker
import EightCompactArithmetic

namespace SunDistinctPowers.EightLocal.SeedChecker
open SimpleGraph

section Walk
variable {m : ℕ} {G : SimpleGraph (Fin m)} (I J : Fin m → Fin m → Fin m)

def walkRowPairs : {u v : Fin m} → G.Walk u v → List (ℕ × ℕ)
  | _, _, .nil => []
  | u, _, @Walk.cons _ _ _ v _ _ p =>
      (weight (I u v),weight (J u v)) :: walkRowPairs p

@[simp] theorem walkRowPairs_length {u v} (p : G.Walk u v) :
    (walkRowPairs I J p).length = p.length := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [walkRowPairs,ih]

@[simp] theorem walkRowPairs_fst_prod {u v} (p : G.Walk u v) :
    ((walkRowPairs I J p).map Prod.fst).prod =
    walkNumerator (fun a b => weight (I a b)) p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [walkRowPairs,walkNumerator,ih]

@[simp] theorem walkRowPairs_snd_prod {u v} (p : G.Walk u v) :
    ((walkRowPairs I J p).map Prod.snd).prod =
    walkNumerator (fun a b => weight (J a b)) p := by
  induction p with
  | nil => rfl
  | cons e p ih => simp [walkRowPairs,walkNumerator,ih]

/-- A valid modular closed walk with non-unit rational gain occurs
among the actual product-filtered ordered row lists. -/
theorem walk_row_lists_in_filtered_pairs {d : ℕ} (hm : 0 < m)
    (x : Fin m → (ZMod d)ˣ)
    (h : ∀ a b, G.Adj a b →
      residueCell x (I a b) a = residueCell x (J a b) b)
    {u : Fin m} (p : G.Walk u u)
    (hg : walkNumerator (fun a b => weight (I a b)) p ≠
      walkNumerator (fun a b => weight (J a b)) p) :
    ((walkRowPairs I J p).map Prod.fst,(walkRowPairs I J p).map Prod.snd) ∈
      labelPairs m d p.length := by
  let N (a b : Fin m) := weight (I a b)
  let D (a b : Fin m) := weight (J a b)
  have ht := walk_telescopes N D x h p
  have hc : (walkNumerator N p : ZMod d) = (walkNumerator D p : ZMod d) := by
    have hh := congrArg (fun z : ZMod d => z * ((x u)⁻¹ : (ZMod d)ˣ)) ht
    simpa [mul_assoc,← Units.val_mul] using hh
  have hw (i : Fin m) : 1 ≤ weight i ∧ weight i ≤ m := by
    unfold weight; have := i.isLt; omega
  have hf {u v} (p : G.Walk u v) (e : ℕ × ℕ) (he : e ∈ walkRowPairs I J p) :
      (1 ≤ e.1 ∧ e.1 ≤ m) ∧ (1 ≤ e.2 ∧ e.2 ≤ m) := by
    induction p with
    | nil => exact (List.not_mem_nil he).elim
    | @cons u v w e' p ih =>
      simp only [walkRowPairs,List.mem_cons] at he
      rcases he with rfl|he
      · exact ⟨hw (I u v),hw (J u v)⟩
      · exact ih he
  apply mem_labelPairs (by simp) (by simp)
  · intro a ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
    exact (hf p q hq).1
  · intro b hb
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    exact (hf p q hq).2
  · rw [walkRowPairs_fst_prod]
    exact mem_weightProductsList.mpr (walkNumerator_mem_weightProducts hm N
      (fun a b _ => hw (I a b)) p le_rfl)
  · rw [walkRowPairs_snd_prod]
    exact mem_weightProductsList.mpr (walkNumerator_mem_weightProducts hm D
      (fun a b _ => hw (J a b)) p le_rfl)
  · simpa using hg
  · rw [walkRowPairs_fst_prod,walkRowPairs_snd_prod]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
end Walk

#print axioms walk_row_lists_in_filtered_pairs
end SunDistinctPowers.EightLocal.SeedChecker
