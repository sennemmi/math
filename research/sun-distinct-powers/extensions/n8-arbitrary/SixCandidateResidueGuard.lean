import SixCandidateDivisorGuard

namespace SunDistinctPowers.EightLocal

attribute [local irreducible] weightProducts

def eligibleSixModulus (d : ℕ) : Bool :=
  decide (Nat.Coprime d 210) && sixDivisorGuard d

def sixGuardBlock (L : List ℕ) (start len : ℕ) : Bool :=
  (List.range' start len).all fun d => !eligibleSixModulus d || L.contains d

theorem six_mem_guard_block {L : List ℕ} {start len d : ℕ}
    (H : sixGuardBlock L start len = true) (h₀ : start ≤ d) (h₁ : d < start+len)
    (h : eligibleSixModulus d = true) : d ∈ L := by
  have hh := List.all_eq_true.mp H d (List.mem_range'.mpr ⟨d-start,by omega,by omega⟩)
  simpa [h] using hh

private theorem nodup_map_injOn {α β : Type*} (f : α → β) (l : List α)
    (hn : (l.map f).Nodup) : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a=b := by
  induction l with
  | nil => simp
  | cons u l ih =>
    obtain ⟨hu,hl⟩ := List.nodup_cons.mp hn
    intro a ha b hb he
    rcases List.mem_cons.mp ha with rfl|haTail
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · rfl
      · exact (hu (List.mem_map.mpr ⟨b,hbTail,he.symm⟩)).elim
    · rcases List.mem_cons.mp hb with rfl|hbTail
      · exact (hu (List.mem_map.mpr ⟨a,haTail,he⟩)).elim
      · exact ih hl a haTail b hbTail he

theorem six_residues_disallow_difference {d : ℕ}
    (H : ((weightProductsList 6 4).map fun a => a % d).Nodup)
    {a b : ℕ} (ha : a ∈ weightProducts 6 4) (hb : b ∈ weightProducts 6 4)
    (hlt : b < a) (hv : d ∣ a-b) : False := by
  have hmod : a ≡ b [MOD d] := ((Nat.modEq_iff_dvd' (by omega : b ≤ a)).mpr hv).symm
  have he := nodup_map_injOn (fun a => a % d) _ H _ (mem_weightProductsList.mpr ha)
    _ (mem_weightProductsList.mpr hb) hmod
  exact hlt.ne he.symm

#print axioms six_mem_guard_block
#print axioms six_residues_disallow_difference
end SunDistinctPowers.EightLocal