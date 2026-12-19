import EightMultisetChecker
import RealMatching

namespace SunDistinctPowers.EightLocal

/-- A complete multiset test at a fixed modulus needs sorted columns
after a single normalization; no distinctness hypothesis is involved. -/
theorem match_units_of_complete_check {m d : ℕ} (hm : 0 < m) (hd : 1 < d)
    (hc : checkTails d (m-1) 1 [1] (normalizedMatchingCheck m d) = true)
    (x : Fin m → (ZMod d)ˣ) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod d) * (x (σ i) : ZMod d)) := by
  let z : Fin m := ⟨0,hm⟩
  let y (i : Fin m) : (ZMod d)ˣ := x i * (x z)⁻¹
  let r (i : Fin m) : ℕ := (y i : ZMod d).val
  letI : NeZero d := ⟨by omega⟩
  letI : Fact (1 < d) := ⟨hd⟩
  have hpos (i : Fin m) : 1 ≤ r i := by
    have hn : (y i : ZMod d) ≠ 0 := Units.ne_zero _
    have hn' : r i ≠ 0 := fun he => hn (by simpa using (ZMod.val_eq_zero _).mp he)
    omega
  have hlt (i : Fin m) : r i < d := ZMod.val_lt _
  have hz : r z = 1 := by
    have he : y z = 1 := by simp [y]
    simp only [r,he,Units.val_one,ZMod.val_one_eq_one_mod]
    exact Nat.mod_eq_of_lt hd
  obtain ⟨τ,hτ⟩ := RealMatching.monotone_permutation r
  let a (i : Fin m) := r (τ i)
  have hz' : a z = 1 := by
    have hh : z ≤ τ.symm z := show z.val ≤ (τ.symm z).val from Nat.zero_le _
    have hm := hτ hh
    simp only [Equiv.apply_symm_apply,hz] at hm
    exact le_antisymm hm (hpos _)
  let xs := (List.ofFn a).tail
  have hsplit : List.ofFn a = 1::xs := by
    cases hl : List.ofFn a with
    | nil =>
      have hh := congrArg List.length hl
      simp at hh
      omega
    | cons b l =>
      have he := congrArg (fun l : List ℕ => l[0]?) hl
      have hb : b = 1 := by simpa [hz',z,hm] using he.symm
      simp [xs,hl,hb]
  have hlen : xs.length = m-1 := by simp [xs]
  have hmem (j : ℕ) (hj : j ∈ xs) : 1 ≤ j ∧ j < d := by
    have hh : j ∈ List.ofFn a := by rw [hsplit]; exact List.mem_cons_of_mem _ hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hh
    exact ⟨hpos _,hlt _⟩
  have hs : (List.ofFn a).Pairwise (· ≤ ·) := by
    apply List.pairwise_iff_get.mpr
    intro i j h
    simpa [List.get_eq_getElem,a] using hτ (show i.val ≤ j.val from h.le)
  have hst := (List.pairwise_cons.mp (hsplit ▸ hs)).2
  have htest := checkTails_sound hc hlen hmem hst
  have htest' : normalizedMatchingCheck m d (List.ofFn a) = true := by
    simpa [hsplit] using htest
  obtain ⟨π,hπ⟩ := matching_of_normalized_check htest'
  refine ⟨π.trans τ,?_⟩
  intro i j h
  have hconv (i : Fin m) : ((a (π i) : ℕ) : ZMod d) = y (τ (π i)) :=
    ZMod.natCast_zmod_val _
  have hh := congrArg (fun t : ZMod d => t * ((x z)⁻¹ : (ZMod d)ˣ)) h
  simp only [Equiv.trans_apply,mul_assoc,← Units.val_mul] at hh
  change ((i.val+1 : ℕ) : ZMod d) * (y (τ (π i)) : ZMod d) =
    ((j.val+1 : ℕ) : ZMod d) * (y (τ (π j)) : ZMod d) at hh
  rw [← hconv i,← hconv j] at hh
  apply hπ
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_mul] using hh)

#print axioms match_units_of_complete_check
end SunDistinctPowers.EightLocal
