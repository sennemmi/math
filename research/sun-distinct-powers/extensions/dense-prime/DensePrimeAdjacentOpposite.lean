import Mathlib.Logic.Function.Basic
import Lean.Elab.Tactic.Omega

/-! One-side antipodal two-hole matching on an even additive cycle, with an
adjacent deleted column pair. Common multiplication by a unit and independent
translations give the generator-distance orbit. -/

namespace DensePrime.AdjacentOpposite

def Row (h u : Nat) : Prop := u < 2*h ∧ u ≠ 0 ∧ u ≠ h
def Col (h u : Nat) : Prop := 2 ≤ u ∧ u < 2*h

def assign (h u : Nat) : Nat := if u < h then u+1 else u

theorem assign_col {h u : Nat} (hh : 2 ≤ h) (hu : Row h u) : Col h (assign h u) := by
  rcases hu with ⟨hu, hzero, hmiddle⟩
  unfold Col assign
  split <;> omega

theorem assign_injective {h u v : Nat} (hu : Row h u) (hv : Row h v)
    (he : assign h u = assign h v) : u = v := by
  rcases hu with ⟨hu,huz,huh⟩
  rcases hv with ⟨hv,hvz,hvh⟩
  by_cases h₁ : u < h <;> by_cases h₂ : v < h <;> simp [assign,h₁,h₂] at he <;> omega

theorem assign_surjective {h v : Nat} (hv : Col h v) :
    ∃ u, Row h u ∧ assign h u = v := by
  rcases hv with ⟨h₂,hv⟩
  by_cases hvh : v ≤ h
  · have ht : v-1 < h := by omega
    exact ⟨v-1, ⟨by omega, by omega, by omega⟩, by simp [assign,ht] <;> omega⟩
  · have ht : ¬v<h := by omega
    exact ⟨v, ⟨hv, by omega, by omega⟩, by simp [assign,ht]⟩

private theorem colour_lower {h u : Nat} (hu : u < h) :
    (u + assign h u) % (2*h) = 2*u+1 := by
  have hu' : u+(u+1) < 2*h := by omega
  rw [assign, if_pos hu, Nat.mod_eq_of_lt hu']
  omega

private theorem colour_upper {h u : Nat} (hu : h ≤ u) (ht : u < 2*h) :
    (u + assign h u) % (2*h) = 2*u-2*h := by
  have hn : ¬u<h := by omega
  have he : u+u = (2*u-2*h)+2*h := by omega
  have hb : 2*u-2*h < 2*h := by omega
  rw [assign, if_neg hn, he, Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hb]

theorem colours_injective {h u v : Nat} (hu : Row h u) (hv : Row h v)
    (he : (u+assign h u) % (2*h) = (v+assign h v) % (2*h)) : u = v := by
  have hu' := hu.1
  have hv' := hv.1
  by_cases h₁ : u<h
  · by_cases h₂ : v<h
    · rw [colour_lower h₁,colour_lower h₂] at he
      omega
    · rw [colour_lower h₁,colour_upper (by omega) hv'] at he
      omega
  · by_cases h₂ : v<h
    · rw [colour_upper (by omega) hu',colour_lower h₂] at he
      omega
    · rw [colour_upper (by omega) hu',colour_upper (by omega) hv'] at he
      omega

/-- An actual rainbow perfect matching on the stated row/column complements. -/
theorem opposite_adjacent_rainbow {h : Nat} (hh : 2 ≤ h) :
    ∃ f : {u // Row h u} → {v // Col h v}, Function.Bijective f ∧
      Function.Injective (fun u => (u.val+(f u).val) % (2*h)) := by
  refine ⟨fun u => ⟨assign h u.val, assign_col hh u.property⟩, ⟨?_,?_⟩, ?_⟩
  · intro u v e
    exact Subtype.ext (assign_injective u.property v.property (congrArg (fun z : {v // Col h v} => z.val) e))
  · intro v
    obtain ⟨u,hu,e⟩ := assign_surjective v.property
    exact ⟨⟨u,hu⟩, Subtype.ext e⟩
  · intro u v e
    exact Subtype.ext (colours_injective u.property v.property e)

#print axioms opposite_adjacent_rainbow

end DensePrime.AdjacentOpposite
