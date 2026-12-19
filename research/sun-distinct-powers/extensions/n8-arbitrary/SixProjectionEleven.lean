import SixPrimeElevenFull
import EightProjectionMatching

namespace SunDistinctPowers.EightLocal

/-- For six slots, a factor 11 is enough, even when projection to
ZMod 11 identifies some or all of the columns. -/
theorem six_matching_of_eleven_dvd {d : ℕ} (h : 11 ∣ d)
    (x : Fin 6 → (ZMod d)ˣ) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d)) :=
  matching_via_unit_projection h six_match_mod_11 x

#print axioms six_matching_of_eleven_dvd
end SunDistinctPowers.EightLocal
