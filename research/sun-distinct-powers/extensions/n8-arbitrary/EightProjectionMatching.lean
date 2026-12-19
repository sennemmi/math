import EightMultisetNormalize

namespace SunDistinctPowers.EightLocal

/-- Project unit columns to any divisor. The premise deliberately
allows repeated projected columns, so no CRT injectivity is needed. -/
theorem matching_via_unit_projection {m d p : ℕ} (hpd : p ∣ d)
    (H : ∀ y : Fin m → (ZMod p)ˣ, ∃ σ : Equiv.Perm (Fin m),
      Function.Injective (fun i => ((i.val+1 : ℕ) : ZMod p) * (y (σ i) : ZMod p)))
    (x : Fin m → (ZMod d)ˣ) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d)) := by
  let f := ZMod.castHom hpd (ZMod p)
  obtain ⟨σ,hs⟩ := H (fun i => Units.map f.toMonoidHom (x i))
  refine ⟨σ,?_⟩
  intro i j hij
  apply hs
  change ((i.val+1 : ℕ) : ZMod p) * f (x (σ i) : ZMod d) =
    ((j.val+1 : ℕ) : ZMod p) * f (x (σ j) : ZMod d)
  simpa only [map_mul,map_natCast] using congrArg f hij

#print axioms matching_via_unit_projection
end SunDistinctPowers.EightLocal
