import RealMatchingComplete

namespace SunDistinctPowers.EightLocal

/-- Once a rational potential is found, any actual collision is
excluded by matching in the rational model. -/
theorem match_of_rational_potential {m : ℕ} {R : Type*} (hm : 3 ≤ m)
    (w x : Fin m → ℚ) (hw : Function.Injective w) (hx : Function.Injective x)
    (hw0 : ∀ i, w i ≠ 0) (hx0 : ∀ i, x i ≠ 0)
    (cell : Fin m → Fin m → R)
    (h : ∀ i j a b, i ≠ j → a ≠ b →
      cell i a = cell j b → w i * x a = w j * x b) :
    ∃ s : Equiv.Perm (Fin m), Function.Injective (fun i => cell i (s i)) := by
  obtain ⟨s,hs⟩ := RealMatchingComplete.signed_real_matching hm
    (fun i => (w i : ℝ)) (fun i => (x i : ℝ))
    (fun i j h => hw (by
      change (w i : ℝ) = (w j : ℝ) at h
      exact_mod_cast h))
    (fun i j h => hx (by
      change (x i : ℝ) = (x j : ℝ) at h
      exact_mod_cast h))
    (fun i h => hw0 i (by exact_mod_cast h))
    (fun i h => hx0 i (by exact_mod_cast h))
  refine ⟨s, ?_⟩
  intro i j hij
  by_contra hne
  apply hne
  apply hs
  change (w i : ℝ) * (x (s i) : ℝ) = (w j : ℝ) * (x (s j) : ℝ)
  exact_mod_cast h i j (s i) (s j) hne (fun he => hne (s.injective he)) hij

#print axioms match_of_rational_potential
end SunDistinctPowers.EightLocal
