import r78_fan
import EightProductWalkBridge

namespace SunDistinctPowers.EightLocal
open SimpleGraph
open SeedChecker

private theorem r78_event_match_or_large {m : ℕ} {R : Type*} [DecidableEq R]
    (hm : 2 ≤ m) (M : Fin m → Fin m → R)
    (h : ¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => M i (σ i))) :
    m*(m-1) ≤ (collisionEvents M).card := by
  obtain ⟨n,he⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm] at he
  subst m
  by_contra hh
  apply h
  apply matching_of_event_bound
  simpa using (lt_of_not_ge hh)

set_option maxHeartbeats 1200000 in
/-- A failure is witnessed by a short chordless collision cycle.
Its oriented row choices are part of the witness. -/
theorem r78_bad_matching_triangle {m d : ℕ} (hw : m=7 ∨ m=8)
    (hd64 : 64 < d) (hmin : 9 < d.minFac)
    (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    (T : (ZMod d)ˣ) (hT : (T : ZMod d) = 2)
    [DecidableRel (residueGraph x).Adj] [DecidableRel (doublingGraph T x).Adj]
    (hD5 : m=8 → (doublingGraph T x).edgeFinset.card ≤ 5)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => residueCell x i (σ i))) :
    ∃ (I J : Fin m → Fin m → Fin m) (u : Fin m) (p : (residueGraph x).Walk u u),
      p.IsCycle ∧ p.length = 3 ∧
      (∀ a b, (residueGraph x).Adj a b → residueCell x (I a b) a = residueCell x (J a b) b) ∧
      (walkNumerator (fun a b => weight (I a b)) p ≠
        walkNumerator (fun a b => weight (J a b)) p) ∧
      (∀ i j : ℕ, i+1 < j → j < p.length → j+1 < p.length+i →
        ¬ (residueGraph x).Adj (p.getVert i) (p.getVert j)) ∧
      m*(m-1) ≤ (collisionEvents (residueCell x)).card := by
  classical
  have hm : 6 ≤ m := by omega
  have hm8 : m ≤ 8 := by omega
  let G := residueGraph x
  let t := if m=8 then 5 else 4
  have hb (i : Fin m) : 0 < weight i ∧ weight i ≤ m := by
    unfold weight
    have := i.isLt
    omega
  let W (i : Fin m) := ZMod.unitOfCoprime (weight i)
    (by exact (Nat.coprime_of_lt_minFac (hb i).1.ne' (by have := (hb i).2; omega)).symm :
      Nat.Coprime (weight i) d)
  have hW (i : Fin m) : (W i : ZMod d) = ((i.val+1 : ℕ) : ZMod d) :=
    ZMod.coe_unitOfCoprime _ _
  have hr : ∀ {i j k l a b : Fin m}, residueCell x i a = residueCell x j b →
      residueCell x k a = residueCell x l b →
      (k.val+1)*(j.val+1) = (i.val+1)*(l.val+1) := by
    intro i j k l a b h₁ h₂
    have he := ratios_equal hm8 hd64 hmin x h₁ h₂
    have he' := (div_eq_div_iff (by exact_mod_cast (hb j).1.ne')
      (by exact_mod_cast (hb l).1.ne')).mp he
    exact_mod_cast he'.symm
  have hscore := modular_collision_score hm hm8 x T hT W hW hr
  have hD := doubling_card_le T x hx
  have lab : ∀ a b : Fin m, ∃ i j : Fin m, G.Adj a b → residueCell x i a = residueCell x j b := by
    intro a b
    by_cases h : G.Adj a b
    · obtain ⟨_,i,j,_,h⟩ := h
      exact ⟨i,j,fun _ => h⟩
    · exact ⟨a,b,fun hc => (h hc).elim⟩
  choose I J hIJ using lab
  let N (a b : Fin m) := weight (I a b)
  let D (a b : Fin m) := weight (J a b)
  let g (a b : Fin m) : ℚˣ := Units.mk0 ((N a b : ℚ) / (D a b : ℚ))
    (div_ne_zero (by exact_mod_cast (hb (I a b)).1.ne')
      (by exact_mod_cast (hb (J a b)).1.ne'))
  have hg (a b : Fin m) : (g a b : ℚ) = (N a b : ℚ) / (D a b : ℚ) := rfl
  have hrev (a b : Fin m) (e : G.Adj a b) : g b a = (g a b)⁻¹ := by
    apply Units.val_injective
    have he := ratios_equal hm8 hd64 hmin x (hIJ b a e.symm) (hIJ a b e).symm
    change (N b a : ℚ) / (D b a : ℚ) = ((g a b)⁻¹ : ℚˣ).val
    rw [he]
    change (weight (J a b) : ℚ) / (weight (I a b) : ℚ) =
      ((weight (I a b) : ℚ) / (weight (J a b) : ℚ))⁻¹
    exact (inv_div _ _).symm
  have hpos (a b : Fin m) (e : G.Adj a b) : 0 < (g a b : ℚ) := by
    rw [hg]
    exact div_pos (by exact_mod_cast (hb (I a b)).1) (by exact_mod_cast (hb (J a b)).1)
  have hNE := r78_event_match_or_large (by omega) (residueCell x) hn
  have hcy : ∃ (u : Fin m) (p : G.Walk u u), p.IsCycle ∧ walkGain g p ≠ 1 := by
    by_contra! h
    apply hn
    refine match_of_positive_balanced_gains (G:=G) g hrev hpos h (fun i => (weight i : ℚ)) ?_ ?_ (residueCell x) ?_
    · intro i j hh
      change (weight i : ℚ) < (weight j : ℚ)
      exact_mod_cast (show weight i < weight j by exact Nat.add_lt_add_right hh 1)
    · intro i
      exact_mod_cast (hb i).1
    · intro i j a b hij hab hh
      have e : G.Adj a b := ⟨hab,i,j,hij,hh⟩
      exact ⟨e, ratios_equal hm8 hd64 hmin x (hIJ _ _ e) hh⟩
  obtain ⟨u,p,hp,hbad,hshort⟩ :=
    exists_shortest_bad_simple_cycle g hrev (by obtain ⟨u,p,_,h⟩ := hcy; exact ⟨u,p,h⟩)
  have hedge := shortest_cycle_edge_budget G g hrev p hp hbad hshort
  have hs := long_cycle_score_weighted (s := (collisionEvents (residueCell x)).card) hedge hD
  have hlen : p.length ≤ t := by
    by_contra h
    rcases hw with rfl|rfl
    · exact (not_lt_of_ge hNE) (hs.2.1 ⟨rfl,by simp [t] at h; omega,by simpa using hscore⟩).2
    · exact (not_lt_of_ge hNE) (hs.2.2 ⟨rfl,by simp [t] at h; omega,by simpa using hscore⟩).2
  have hthree : p.length = 3 := by
    have hlo := hp.three_le_length
    by_contra hnot
    have h4 : 4 ≤ p.length := by omega
    have hh := r78_shortest_cycle_edge_budget G g hrev p hp h4 hbad hshort
    simp only [G] at hh
    rcases hw with rfl|rfl
    · have he : p.length = 4 := by simp [t] at hlen; omega
      rw [he] at hh
      norm_num at hscore
      omega
    · have hdd := hD5 rfl
      have he : p.length = 4 ∨ p.length = 5 := by simp [t] at hlen; omega
      rcases he with h|h <;> rw [h] at hh <;> simp at hscore <;> omega
  refine ⟨I,J,u,p,hp,hthree,hIJ,?_,?_,hNE⟩
  · intro he
    apply hbad
    apply Units.val_injective
    rw [walkGain_as_fraction N D g (fun a b _ => hg a b) p]
    change (walkNumerator N p : ℚ) / (walkNumerator D p : ℚ) = 1
    rw [show walkNumerator N p = walkNumerator D p from he]
    exact div_self (by exact_mod_cast (walkNumerator_pos D (fun a b _ => (hb (J a b)).1) p).ne')
  · intro i j hij hj hw
    exact shortest_no_chord g hrev p hbad hshort hij hj hw

/-- The products of the three witnessed row choices share a residue and
are distinct. This is the exact product guard interface. -/
theorem r78_triangle_product_collision {m d : ℕ} (hm : 0 < m)
    (x : Fin m → (ZMod d)ˣ) (I J : Fin m → Fin m → Fin m)
    (h : ∀ a b, (residueGraph x).Adj a b →
      residueCell x (I a b) a = residueCell x (J a b) b)
    {u : Fin m} (p : (residueGraph x).Walk u u) (hlen : p.length = 3)
    (hbad : walkNumerator (fun a b => weight (I a b)) p ≠
      walkNumerator (fun a b => weight (J a b)) p) :
    ((walkRowPairs I J p).map Prod.fst,(walkRowPairs I J p).map Prod.snd) ∈
      labelPairs m d 3 := by
  rw [← hlen]
  exact walk_row_lists_in_filtered_pairs I J hm x h p hbad

#print axioms r78_bad_matching_triangle
#print axioms r78_triangle_product_collision
end SunDistinctPowers.EightLocal