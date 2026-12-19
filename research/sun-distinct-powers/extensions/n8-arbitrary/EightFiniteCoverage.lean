import EightFiniteDispatch
import FourZMod

namespace SunDistinctPowers.EightLocal
open Function
open SunPower.ScaledValuation

/-- One local unit matching problem, with the precise weights used by
the six-, seven-, and eight-slot branches of the certified layout. -/
def ConsecutiveUnitMatching (d m : ℕ) : Prop :=
  ∀ x : Fin m → (ZMod d)ˣ, Injective x →
    ∃ σ : Equiv.Perm (Fin m), Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d))

def PositivePrimePower (d : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 9 < p ∧ d = p^(k+1)

/-- The finite interval containing every mixed-modulus case left by the
paper short-cycle reduction. This is an exposed proof premise, not a
certificate produced by the external search. -/
def MixedFiniteCoverage : Prop :=
  ∀ (m : Fin 9) (d : Fin 32768), 6 ≤ m.val → 1 < d.val → 9 < d.val.minFac →
    ¬ PositivePrimePower d.val → ConsecutiveUnitMatching d.val m.val

/-- The currently separate, not assumed true, specialization of the
large-modulus gain-graph argument. This is not part of the finite scan. -/
def MixedAboveCutoffReduction : Prop :=
  ∀ (m d : ℕ), 6 ≤ m → m ≤ 8 → 32768 ≤ d → 9 < d.minFac →
    ¬ PositivePrimePower d → ConsecutiveUnitMatching d m

/-- Compatibility with an independent certificate of the actual
finite interval and an independently supplied large-modulus proof. -/
theorem bulk_matching_of_coverage (hF : MixedFiniteCoverage)
    (hL : MixedAboveCutoffReduction) {m d : ℕ} (hm : 6 ≤ m) (hm8 : m ≤ 8)
    (hd : 1 < d) (hmin : 9 < d.minFac) :
    ConsecutiveUnitMatching d m := by
  by_cases hh : PositivePrimePower d
  · obtain ⟨p,k,hp,hp9,rfl⟩ := hh
    let : Fact p.Prime := ⟨hp⟩
    intro x hx
    interval_cases m
    · exact six_prime_power_local (p:=p) (k:=k) hp9
        (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
    · exact seven_prime_power_local (p:=p) (k:=k) hp9
        (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
    · exact eight_prime_power (p:=p) (k:=k) hp9
        (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
  · by_cases h : d < 32768
    · exact hF ⟨m,by omega⟩ ⟨d,h⟩ hm hd hmin hh
    · exact hL m d hm hm8 (by omega) hmin hh

private theorem list_weight_eq {n : ℕ} {w v : Fin n → ℕ}
    (h : List.ofFn w = List.ofFn v) : w = v := by
  funext i
  simpa using congrArg (fun l : List ℕ => l[i.val]?) h

/-- Finite-class matching with the four-slot mixed proof, and an explicit
conditional interface only for the remaining widths 6, 7, and 8. -/
theorem finite_class_on_table_with_coverage {G : Type*} [Group G] {m : ℕ}
    (hm : 0 < m) (hm8 : m ≤ 8)
    (y : Fin m → G) (hy : Injective y) (x : G) (hx : IsOfFinOrder x)
    (hgroup : ∀ i, Subgroup.zpowers (y i) = Subgroup.zpowers x) (w : Fin m → ℕ)
    (hb : List.ofFn w ∈ permittedWeights m) (hw : ∀ i, w i ≤ 8)
    (hmin : 9 < (orderOf x).minFac)
    (hbulk : 6 ≤ m → ConsecutiveUnitMatching (orderOf x) m) :
    ∃ σ : Equiv.Perm (Fin m), Injective (fun i => (y (σ i))^(w i)) := by
  have hd : 1 < orderOf x := by
    have hh := hx.orderOf_pos
    by_contra h
    have : orderOf x = 1 := by omega
    simp [this] at hmin
  by_cases h4 : m=4
  · subst m
    apply finite_generator_class_matching x hx y hy hgroup w
    simp only [permittedWeights,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h|h
    · have he : w = fun i : Fin 4 => 1+i.val := list_weight_eq (h.trans (by decide))
      rw [he]
      exact four_zmod_all_allowed hd hmin 0
    · have he : w = fun i : Fin 4 => 5+i.val := list_weight_eq (h.trans (by decide))
      rw [he]
      exact four_zmod_all_allowed hd hmin 1
  · by_cases h6 : 6 ≤ m
    · apply finite_generator_class_matching x hx y hy hgroup w
      interval_cases m
      all_goals
        have he : w = fun i => i.val+1 := list_weight_eq (by simpa [permittedWeights] using hb)
        rw [he]
        exact hbulk (by decide)
    · apply finite_class_on_table hm hm8 y hy x hx hgroup w hb hw hmin
      intro h
      exact (h.elim h4 h6).elim

#print axioms bulk_matching_of_coverage
#print axioms finite_class_on_table_with_coverage
end SunDistinctPowers.EightLocal
