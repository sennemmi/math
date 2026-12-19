import EightPotentialTransfer
import RealMatching
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace SunDistinctPowers.EightLocal
open SimpleGraph

section Walks
variable {V A : Type*} {G : SimpleGraph V} [CommGroup A]

/-- Multiplicative gain of a walk; the label function ignores the adjacency proof. -/
def walkGain (g : V → V → A) : {u v : V} → G.Walk u v → A
  | _, _, .nil => 1
  | u, _, @Walk.cons _ _ _ v _ _ p => g u v * walkGain g p

@[simp] theorem walkGain_nil (g : V → V → A) (u : V) :
    walkGain g (Walk.nil : G.Walk u u) = 1 := rfl

@[simp] theorem walkGain_cons (g : V → V → A) {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) :
    walkGain g (Walk.cons h p) = g u v * walkGain g p := rfl

@[simp] theorem walkGain_copy (g : V → V → A) {u v u' v' : V}
    (p : G.Walk u v) (hu : u = u') (hv : v = v') :
    walkGain g (p.copy hu hv) = walkGain g p := by subst u'; subst v'; rfl

@[simp] theorem walkGain_append (g : V → V → A) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkGain g (p.append q) = walkGain g p * walkGain g q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih,mul_assoc]

theorem walkGain_reverse (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹) {u v : V} (p : G.Walk u v) :
    walkGain g p.reverse = (walkGain g p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons u v w h p ih =>
    simp [Walk.reverse_cons,Walk.concat_eq_append,ih,hg _ _ h,mul_comm]

/-- A shortest bad closed walk has no internal repetitions. In particular
testing simple cycles suffices; reciprocal two-edge walks have gain one. -/
theorem closed_unit_gain_of_simple (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    (hs : ∀ u (p : G.Walk u u), p.IsCycle → walkGain g p = 1) :
    ∀ u (p : G.Walk u u), walkGain g p = 1 := by
  suffices h : ∀ n : ℕ, ∀ u (p : G.Walk u u), p.length = n → walkGain g p = 1 from
    fun u p => h p.length u p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u p hn
    cases p with
    | nil => simp
    | @cons _ v _ h q =>
      have hn' : q.length+1 = n := hn
      by_cases hqr : q.IsPath
      · by_cases h3 : 3 ≤ n
        · apply hs
          exact Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨by simpa using hqr, by omega⟩
        · cases q with
          | nil => exact (G.irrefl h).elim
          | @cons _ z _ h' r =>
            have hz : r.length = 0 := by simp at hn'; omega
            have hr : r.Nil := Walk.length_eq_zero_iff.mp hz
            cases hr
            simp [hg _ _ h]
      · have hnot : ¬ Set.InjOn q.getVert {i | i ≤ q.length} :=
          fun hh => hqr ((Walk.IsPath.getVert_injOn_iff _).mp hh)
        obtain ⟨i,hi,j,hj,heq,hne⟩ : ∃ i ≤ q.length, ∃ j ≤ q.length,
            q.getVert i = q.getVert j ∧ i ≠ j := by
          simpa [Set.InjOn] using hnot
        wlog hij : i < j generalizing i j
        · exact this j hj i hi heq.symm hne.symm (by omega)
        let t := q.drop i
        have hclose : t.getVert (j-i) = q.getVert i := by
          change (q.drop i).getVert (j-i) = q.getVert i
          rw [Walk.drop_getVert, show i+(j-i)=j by omega]
          exact heq.symm
        let loop : G.Walk (q.getVert i) (q.getVert i) := (t.take (j-i)).copy rfl hclose
        let remainder : G.Walk u u := Walk.cons h ((q.take i).append ((t.drop (j-i)).copy hclose rfl))
        have hlen₁ : loop.length < n := by
          simp [loop,t,Walk.take_length,Walk.drop_length]
          omega
        have hlen₂ : remainder.length < n := by
          simp [remainder,t,Walk.take_length,Walk.drop_length]
          omega
        have hL := ih loop.length hlen₁ _ loop rfl
        have hR := ih remainder.length hlen₂ _ remainder rfl
        have hA := congrArg (walkGain g) (q.append_take_drop_eq i)
        have hB := congrArg (walkGain g) (t.append_take_drop_eq (j-i))
        simp only [walkGain_append] at hA hB
        simp only [loop,walkGain_copy] at hL
        simp only [remainder,walkGain_cons,walkGain_append,walkGain_copy] at hR
        rw [walkGain_cons, ← hA]
        change g u v * (walkGain g (q.take i) * walkGain g t) = 1
        rw [← hB,hL,one_mul]
        exact hR

/-- Independent of the choice of root path once every closed walk is balanced. -/
theorem exists_gain_potential (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    (hs : ∀ u (p : G.Walk u u), p.IsCycle → walkGain g p = 1)
    (P : A → Prop) (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a*b))
    (hP : ∀ u v, G.Adj u v → P (g u v)) :
    ∃ y : V → A, (∀ u v, G.Adj u v → y u * g u v = y v) ∧ ∀ v, P (y v) := by
  classical
  have hclosed := closed_unit_gain_of_simple g hg hs
  have hr : ∀ c : G.ConnectedComponent, ∃ v, G.connectedComponentMk v = c := by
    intro c
    induction c using ConnectedComponent.ind with
    | h v => exact ⟨v,rfl⟩
  choose root hroot using hr
  let c := G.connectedComponentMk
  have hreach (v : V) : G.Reachable (root (c v)) v := ConnectedComponent.exact (hroot (c v))
  let p (v : V) : G.Walk (root (c v)) v := Classical.choice (hreach v)
  have hPg {u v : V} (r : G.Walk u v) : P (walkGain g r) := by
    induction r with
    | nil => exact h1
    | cons h r ih => exact hmul _ _ (hP _ _ h) ih
  refine ⟨fun v => walkGain g (p v),?_,fun v => hPg (p v)⟩
  intro u v h
  have he : root (c v) = root (c u) := congrArg root (ConnectedComponent.sound h.reachable).symm
  let q := (p v).copy he rfl
  have hc := hclosed _ (((p u).concat h).append q.reverse)
  rw [walkGain_append, walkGain_reverse g hg,Walk.concat_eq_append] at hc
  simp only [walkGain_append,walkGain_cons,walkGain_nil,mul_one,q,walkGain_copy] at hc
  exact mul_inv_eq_one.mp hc

/-- A shortest unbalanced closed walk cannot have a proper chord split.
The graph-theoretic split supplies the two complementary (oriented) arcs. -/
theorem no_chord_split_of_shortest (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {u v : V} (a : G.Walk u v) (b : G.Walk v u)
    (hbad : walkGain g (a.append b) ≠ 1)
    (hmin : ∀ z (p : G.Walk z z), p.length < (a.append b).length → walkGain g p = 1)
    (ha : 2 ≤ a.length) (hb : 2 ≤ b.length) : ¬ G.Adj u v := by
  intro h
  have hA := hmin _ (a.concat h.symm) (by simp; omega)
  have hB := hmin _ (b.concat h) (by simp; omega)
  simp only [Walk.concat_eq_append,walkGain_append,walkGain_cons,walkGain_nil,mul_one,hg _ _ h] at hA hB
  apply hbad
  rw [walkGain_append]
  calc
    walkGain g a * walkGain g b =
        (walkGain g a * (g u v)⁻¹) * (walkGain g b * g u v) := by simp [mul_comm,mul_left_comm,mul_assoc]
    _ = 1 := by rw [hA,hB,one_mul]

/-- A nonconsecutive pair in the vertex order of a shortest bad closed
walk cannot be joined by a chord. The inequalities exclude the wraparound
edge between the first and last displayed vertices. -/
theorem shortest_no_chord (g : V → V → A)
    (hg : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    {u : V} (p : G.Walk u u) (hbad : walkGain g p ≠ 1)
    (hmin : ∀ z (q : G.Walk z z), q.length < p.length → walkGain g q = 1)
    {i j : ℕ} (hij : i+1 < j) (hj : j < p.length) (hwrap : j+1 < p.length+i) :
    ¬ G.Adj (p.getVert i) (p.getVert j) := by
  let pre := p.take i
  let t := p.drop i
  have hv : t.getVert (j-i) = p.getVert j := by
    change (p.drop i).getVert (j-i) = p.getVert j
    rw [Walk.drop_getVert, show i+(j-i)=j by omega]
  let a := (t.take (j-i)).copy rfl hv
  let post := (t.drop (j-i)).copy hv rfl
  let b := post.append pre
  have ha : a.length = j-i := by
    simp [a,t,Walk.take_length,Walk.drop_length]
    omega
  have hb : b.length = p.length-j+i := by
    simp [b,post,t,pre,Walk.take_length,Walk.drop_length]
    omega
  have hlen : (a.append b).length = p.length := by simp [ha,hb]; omega
  have hgg : walkGain g (a.append b) = walkGain g p := by
    have hA := congrArg (walkGain g) (p.append_take_drop_eq i)
    have hB := congrArg (walkGain g) (t.append_take_drop_eq (j-i))
    simp only [walkGain_append] at hA hB
    rw [← hA]
    change walkGain g (a.append b) = walkGain g pre * walkGain g t
    simp only [a,b,post,walkGain_append,walkGain_copy,← hB]
    ac_rfl
  exact no_chord_split_of_shortest g hg a b (hgg ▸ hbad)
    (fun z q hq => hmin z q (by rwa [hlen] at hq)) (by omega) (by omega)

end Walks

/-- Numerical end of the chord and score argument. The caller supplies the
missing-edge inequality in doubled form and the degree-two bonus bound. -/
theorem long_cycle_score {m l e s : ℕ}
    (he : 2*e + l*(l-3) ≤ m*(m-1)) (hs : s ≤ 2*e+m) :
    ((m=6 ∧ 5≤l) → s≤26 ∧ s<30) ∧
    ((m=7 ∧ 5≤l) → s≤39 ∧ s<42) ∧
    ((m=8 ∧ 6≤l) → s≤54 ∧ s<56) := by
  have h5 (hl : 5 ≤ l) : 10 ≤ l*(l-3) := by
    exact Nat.mul_le_mul hl (show 2 ≤ l-3 by omega)
  have h6 (hl : 6 ≤ l) : 18 ≤ l*(l-3) := by
    exact Nat.mul_le_mul hl (show 3 ≤ l-3 by omega)
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨rfl,hl⟩
  · have := h5 hl; omega
  · have := h5 hl; omega
  · have := h6 hl; omega

section Positive
variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A positive rational potential gives a matching by ordering the
magnitudes. Coincident potentials do not cause a problem. -/
theorem match_of_positive_balanced_gains {R : Type*} (g : Fin n → Fin n → ℚˣ)
    (hrev : ∀ u v, G.Adj u v → g v u = (g u v)⁻¹)
    (hp : ∀ u v, G.Adj u v → 0 < (g u v : ℚ))
    (hs : ∀ u (p : G.Walk u u), p.IsCycle → walkGain g p = 1)
    (w : Fin n → ℚ) (hw : StrictMono w) (hw0 : ∀ i, 0 < w i)
    (cell : Fin n → Fin n → R)
    (hcollision : ∀ i j a b, i ≠ j → a ≠ b → cell i a = cell j b →
       G.Adj a b ∧ (g a b : ℚ) = w i / w j) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => cell i (σ i)) := by
  obtain ⟨z,hz,hzpos⟩ := exists_gain_potential g hrev hs
    (fun a => 0 < (a : ℚ)) (by simp)
    (by intro a b ha hb; simpa using mul_pos ha hb) hp
  let y : Fin n → ℚ := fun i => (z i : ℚ)
  obtain ⟨σ,hσ⟩ := RealMatching.absolute_slopes_assign w y hw hw0
    (fun i => (hzpos i).ne')
  refine ⟨σ,?_⟩
  intro i j h
  by_contra hne
  obtain ⟨he,hgain⟩ := hcollision i j (σ i) (σ j) hne
    (fun hh => hne (σ.injective hh)) h
  have heq := congrArg (fun a : ℚˣ => (a : ℚ)) (hz _ _ he)
  change y (σ i) * (g (σ i) (σ j) : ℚ) = y (σ j) at heq
  rw [hgain, ← mul_div_assoc] at heq
  exact hne (hσ (by simpa [mul_comm] using (div_eq_iff (hw0 j).ne').mp heq))
end Positive

#print axioms match_of_positive_balanced_gains
#print axioms closed_unit_gain_of_simple
#print axioms exists_gain_potential
#print axioms no_chord_split_of_shortest
#print axioms shortest_no_chord
#print axioms long_cycle_score
end SunDistinctPowers.EightLocal
