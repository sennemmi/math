import FourPrimePower
import FiveZMod
import SixPrimePower
import SevenPrimePower
import ScaledPrimePowerEight
import ShiftedTripleAll
import EightTableProperties
import EightPair
import AsymptoticSun

namespace SunDistinctPowers.EightLocal
open SunPower.ScaledValuation
open Function

private theorem weight_eq {n : ℕ} {w v : Fin n → ℕ}
    (h : List.ofFn w = List.ofFn v) : w = v := by
  funext i
  simpa using congrArg (fun l : List ℕ => l[i.val]?) h

private theorem weights_two (w : Fin 2 → ℕ) :
    List.ofFn w = [w 0,w 1] := by simp [List.ofFn_succ]

private theorem match_two {G : Type*} [Group G] (y : Fin 2 → G) (w : Fin 2 → ℕ)
    (hmin : 9 < (orderOf (y 0)).minFac) (hd : 1 < orderOf (y 0))
    (hb : List.ofFn w ∈ permittedWeights 2) (hw : ∀ i, w i ≤ 8) :
    ∃ σ : Equiv.Perm (Fin 2), Injective (fun i => (y (σ i))^(w i)) := by
  have hp := hb
  rw [weights_two] at hp
  have hlt : w 0 < w 1 := by
    have hh := permitted_weights_increasing (by decide : 2 ≤ 8) hp
    simpa using hh
  rcases pair_of_coprime_square_difference (y 0) (y 1) hd hlt
    (pair_table_coprime hmin (hw 0) (hw 1) hp) with h|h
  · refine ⟨Equiv.refl _,?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h hij).elim | exact (h hij.symm).elim
  · refine ⟨Equiv.swap 0 1,?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl |
      exact (h (by simpa using hij)).elim | exact (h (by simpa using hij.symm)).elim

private theorem match_three {d : ℕ} (hd : 1 < d) (hm : 9 < d.minFac)
    (w : Fin 3 → ℕ) (hb : List.ofFn w ∈ permittedWeights 3)
    (q : Fin 3 → (ZMod d)ˣ) (hq : Injective q) :
    ∃ σ : Equiv.Perm (Fin 3), Injective (fun i => (w i : ZMod d)*(q (σ i) : ZMod d)) := by
  simp only [permittedWeights,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with h|h|h|h
  · have he : w = fun i : Fin 3 => i.val+1 := weight_eq (h.trans (by decide))
    rw [he]
    apply triple_123_zmod (lt_of_lt_of_le hm (Nat.minFac_le (by omega))) _ q
    intro i
    exact (Nat.coprime_of_lt_minFac (by have := i.isLt; omega) (by have := i.isLt; omega)).symm
  · have he : w = fun i : Fin 3 => 4+i.val := weight_eq (h.trans (by decide))
    rw [he]
    exact triple_456_all_allowed hd hm q hq
  · have he : w = fun i : Fin 3 => 5+i.val := weight_eq (h.trans (by decide))
    rw [he]
    exact triple_567_all_allowed hd hm q hq
  · have he : w = fun i : Fin 3 => 6+i.val := weight_eq (h.trans (by decide))
    rw [he]
    exact triple_678_all_allowed hd hm q hq

/-- Finite class dispatch for exactly the weight lists used by the certificate. -/
theorem finite_class_on_table {G : Type*} [Group G] {m : ℕ} (hm : 0 < m) (hm8 : m ≤ 8)
    (y : Fin m → G) (hy : Injective y) (x : G) (hx : IsOfFinOrder x)
    (hgroup : ∀ i, Subgroup.zpowers (y i) = Subgroup.zpowers x) (w : Fin m → ℕ)
    (hb : List.ofFn w ∈ permittedWeights m) (hw : ∀ i, w i ≤ 8)
    (hmin : 9 < (orderOf x).minFac)
    (hprime : m = 4 ∨ 6 ≤ m → ∃ p k : ℕ, p.Prime ∧ 9 < p ∧ orderOf x = p^(k+1)) :
    ∃ σ : Equiv.Perm (Fin m), Injective (fun i => (y (σ i))^(w i)) := by
  have hd : 1 < orderOf x := by
    have hh := hx.orderOf_pos
    by_contra h
    have : orderOf x = 1 := by omega
    simp [this] at hmin
  interval_cases m
  · exact ⟨Equiv.refl _, fun _ _ _ => Subsingleton.elim _ _⟩
  · have horder : orderOf (y 0) = orderOf x := by
      simpa [Nat.card_zpowers] using congrArg (fun S : Subgroup G => Nat.card S) (hgroup 0)
    exact match_two y w (by rw [horder]; exact hmin) (by rwa [horder]) hb hw
  · exact finite_generator_class_matching x hx y hy hgroup w (match_three hd hmin w hb)
  · apply finite_generator_class_matching x hx y hy hgroup w
    obtain ⟨p,k,hp,hp9,he⟩ := hprime (Or.inl rfl)
    rw [he]
    letI : Fact p.Prime := ⟨hp⟩
    intro q hq
    simp only [permittedWeights,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h|h
    · have hw' : w = fun i : Fin 4 => 1+i.val := weight_eq (h.trans (by decide))
      rw [hw']
      exact four_low_prime_power (p := p) (k := k) hp9 (fun i => (q i : ZMod (p^(k+1)))) (Units.val_injective.comp hq)
    · have hw' : w = fun i : Fin 4 => 5+i.val := weight_eq (h.trans (by decide))
      rw [hw']
      exact four_high_prime_power (p := p) (k := k) hp9 (fun i => (q i : ZMod (p^(k+1)))) (Units.val_injective.comp hq)
  · apply finite_generator_class_matching x hx y hy hgroup w
    have hw' : w = fun i : Fin 5 => i.val+1 := weight_eq (by simpa [permittedWeights] using hb)
    rw [hw']
    exact five_zmod_all_allowed hd hmin
  all_goals
    apply finite_generator_class_matching x hx y hy hgroup w
    obtain ⟨p,k,hp,hp9,he⟩ := hprime (Or.inr (by decide))
    rw [he]
    letI : Fact p.Prime := ⟨hp⟩
  · have hw' : w = fun i : Fin 6 => i.val+1 := weight_eq (by simpa [permittedWeights] using hb)
    rw [hw']
    exact fun q hq => six_prime_power_local (p := p) (k := k) hp9 (fun i => (q i : ZMod (p^(k+1)))) (Units.val_injective.comp hq)
  · have hw' : w = fun i : Fin 7 => i.val+1 := weight_eq (by simpa [permittedWeights] using hb)
    rw [hw']
    exact fun q hq => seven_prime_power_local (p := p) (k := k) hp9 (fun i => (q i : ZMod (p^(k+1)))) (Units.val_injective.comp hq)
  · have hw' : w = fun i : Fin 8 => i.val+1 := weight_eq (by simpa [permittedWeights] using hb)
    rw [hw']
    exact fun q hq => eight_prime_power (p := p) (k := k) hp9 (fun i => (q i : ZMod (p^(k+1)))) (Units.val_injective.comp hq)
#print axioms finite_class_on_table
end SunDistinctPowers.EightLocal
