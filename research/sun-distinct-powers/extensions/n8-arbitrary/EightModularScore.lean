import EightRatioTable

namespace SunDistinctPowers.EightLocal
open SimpleGraph

section
variable {m d : ℕ}

def residueCell (x : Fin m → (ZMod d)ˣ) (i a : Fin m) : ZMod d :=
  ((i.val+1 : ℕ) : ZMod d) * x a

def residueGraph (x : Fin m → (ZMod d)ˣ) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ∃ i j : Fin m, i ≠ j ∧ residueCell x i a = residueCell x j b
  symm := ⟨fun {a b} ⟨hab,i,j,hij,h⟩ => ⟨hab.symm,j,i,hij.symm,h.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

def doublingGraph (T : (ZMod d)ˣ) (x : Fin m → (ZMod d)ˣ) : SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ (x b = T * x a ∨ x a = T * x b)
  symm := ⟨fun {a b} ⟨h,e⟩ => ⟨h.symm,e.symm⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem doubling_degree_le (T : (ZMod d)ˣ) (x : Fin m → (ZMod d)ˣ)
    (hx : Function.Injective x) [DecidableRel (doublingGraph T x).Adj] (a : Fin m) :
    (doublingGraph T x).degree a ≤ 2 := by
  classical
  let G := doublingGraph T x
  let f (b : G.neighborSet a) : Bool := decide (x b.val = T*x a)
  have hi : Function.Injective f := by
    intro b c hh
    have hb : x b.val = T*x a ∨ x a = T*x b.val := b.property.2
    have hc : x c.val = T*x a ∨ x a = T*x c.val := c.property.2
    by_cases h : x b.val = T*x a
    · have he : x c.val = T*x a := by simpa [f,h] using hh.symm
      exact Subtype.ext (hx (h.trans he.symm))
    · have he : x c.val ≠ T*x a := by simpa [f,h] using hh.symm
      exact Subtype.ext (hx (mul_left_cancel ((hb.resolve_left h).symm.trans (hc.resolve_left he))))
  have h := Fintype.card_le_of_injective f hi
  rw [G.card_neighborSet_eq_degree] at h
  exact h

theorem doubling_card_le (T : (ZMod d)ˣ) (x : Fin m → (ZMod d)ˣ)
    (hx : Function.Injective x) [DecidableRel (doublingGraph T x).Adj] :
    (doublingGraph T x).edgeFinset.card ≤ m := by
  have h : (∑ i, (doublingGraph T x).degree i) ≤ ∑ _ : Fin m, (2 : ℕ) :=
    Finset.sum_le_sum (fun i _ => doubling_degree_le T x hx i)
  rw [(doublingGraph T x).sum_degrees_eq_twice_card_edges] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  change 2*(doublingGraph T x).edgeFinset.card ≤ m*2 at h
  omega

/-- Oriented column pairs are counted once. Distinct representations
of a congruence have the same rational ratio under the supplied no-wrap
property. Only doubling can consume the extra budget. -/
theorem modular_collision_score {m d : ℕ} (hm : 6 ≤ m) (hm8 : m ≤ 8)
    (x : Fin m → (ZMod d)ˣ) (T : (ZMod d)ˣ)
    (hT : (T : ZMod d) = 2)
    (W : Fin m → (ZMod d)ˣ)
    (hW : ∀ i, (W i : ZMod d) = ((i.val+1 : ℕ) : ZMod d))
    [DecidableRel (residueGraph x).Adj] [DecidableRel (doublingGraph T x).Adj]
    (hRatio : ∀ {i j k l a b : Fin m},
      residueCell x i a = residueCell x j b → residueCell x k a = residueCell x l b →
      (k.val+1)*(j.val+1) = (i.val+1)*(l.val+1)) :
    (collisionEvents (residueCell x)).card ≤
      2*(residueGraph x).edgeFinset.card + (if m=8 then 2 else 1)*(doublingGraph T x).edgeFinset.card := by
  classical
  apply event_bound_from_fibres
  intro a b hab
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter
    (fun p => p.1 ≠ p.2 ∧ residueCell x p.1 a = residueCell x p.2 b)
  change S.card ≤ _ 
  by_cases hS : S.Nonempty
  · obtain ⟨⟨i,j⟩,hp⟩ := hS
    have he := (Finset.mem_filter.mp hp).2
    have hR : (residueGraph x).Adj a b := ⟨hab.ne,i,j,he⟩
    have hsub : S ⊆ rationalRowFibre m i j := by
      intro p hp
      have hh := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.1,hRatio he.2 hh.2⟩
    have hD : doublingRows i j → (doublingGraph T x).Adj a b := by
      intro h
      have he' : W i * x a = W j * x b := Units.val_injective (by
        simpa [residueCell,hW] using he.2)
      refine ⟨hab.ne,?_⟩
      rcases h with hh|hh
      · left
        have hwi : W i = W j*T := by
          apply Units.val_injective
          rw [Units.val_mul,hW,hW,hT,hh,Nat.cast_mul]
          ring
        rw [hwi,mul_assoc] at he'
        exact (mul_left_cancel he').symm
      · right
        have hwj : W j = W i*T := by
          apply Units.val_injective
          rw [Units.val_mul,hW,hW,hT,hh,Nat.cast_mul]
          ring
        rw [hwj,mul_assoc] at he'
        exact mul_left_cancel he'
    refine (Finset.card_le_card hsub).trans ((rationalRowFibre_le hm hm8 i j he.1).trans ?_)
    by_cases h : doublingRows i j
    · simp [h,hR,hD h]
    · simp [h,hR]
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp [he]
end

#print axioms modular_collision_score
#print axioms doubling_card_le
end SunDistinctPowers.EightLocal
