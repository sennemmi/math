import SmallResidues
import PrimePartial
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 100000
set_option maxHeartbeats 300000000
namespace Sun34.Small
theorem norm5_3 : normalized 5 3 := by unfold normalized; decide +kernel

theorem partial3 : Full.Partial (ZMod 3) := by
  intro n hn x t hx
  rw [ZMod.card] at hn
  interval_cases n
  · exact zero x t
  · exact lift norm3_0 x t hx
  · exact lift norm3_1 x t hx

theorem partial5 : Full.Partial (ZMod 5) := by
  intro n hn x t hx
  rw [ZMod.card] at hn
  interval_cases n
  · exact zero x t
  · exact lift norm5_0 x t hx
  · exact lift norm5_1 x t hx
  · exact lift norm5_2 x t hx
  · exact lift norm5_3 x t hx

theorem transport {H K :Type*} [Fintype H] [AddCommGroup H] [Fintype K] [AddCommGroup K]
    (e:H≃+K) (k : Full.Partial K) : Full.Partial H := by
  intro n hn x t hx
  obtain ⟨σ,hs⟩ := k n (by simpa only [←Fintype.card_congr e.toEquiv] using hn)
    (fun i=>e (x i)) (fun i=>e (t i)) (e.injective.comp hx)
  exact ⟨σ,fun _ _ eq=>hs (by simpa only [←map_add] using congrArg e eq)⟩

theorem global {I G :Type*} [Fintype I] [AddCommGroup G] (H : AddSubgroup G) [Fintype H]
    (typeH : Nonempty (H≃+ZMod 3) ∨ Nonempty (H≃+ZMod 5))
    (a b : I→G) (ha : Function.Injective a) (hb : Function.Injective b)
    (α β:G) (ca:∀ i,a i+a i-α∈H) (cb:∀ i,b i+b i-β∈H) : EitherMatch a b := by
  apply Full.global_of_partial H _ a b ha hb α β ca cb
  rcases typeH with ⟨e⟩ | ⟨e⟩
  · exact transport (Classical.choice e) partial3
  · exact transport (Classical.choice e) partial5

#print axioms partial3
#print axioms partial5
#print axioms global
end Sun34.Small