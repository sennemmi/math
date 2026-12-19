import DensePrimeTwoHoleTransport
import Mathlib.Tactic.SplitIfs

/-! A direct one-swap formula for an antipodal row pair and column gap two.
For odd bases, combining this with the adjacent gap covers both parities
of every unit projected distance. The scaled statement keeps the exact
antipodal preservation hypothesis explicit. -/
namespace DensePrime.AntipodalDistanceTwo

open DensePrime.TwoHoleTransport DensePrime.PathSlots

def assign (h u : Nat) : Nat :=
  if u=1 then 1
  else if u=h-1 then h+1
  else if u=h+1 then h
  else if u<h then u+1
  else u

theorem assign_col {h u : Nat} (hh : 3 ≤ h)
    (hr : u<2*h ∧ u≠0 ∧ u≠h) :
    assign h u<2*h ∧ assign h u≠0 ∧ assign h u≠2 := by
  rcases hr with ⟨hi,h₀,h₁⟩
  unfold assign
  split_ifs <;> omega

theorem assign_inj {h u v : Nat} (hh : 3 ≤ h)
    (hu : u<2*h ∧ u≠0 ∧ u≠h) (hv : v<2*h ∧ v≠0 ∧ v≠h)
    (he : assign h u=assign h v) : u=v := by
  rcases hu with ⟨hu,huz,huh⟩
  rcases hv with ⟨hv,hvz,hvh⟩
  unfold assign at he
  split_ifs at he <;> omega

theorem assign_onto {h v : Nat} (hh : 3 ≤ h)
    (hc : v<2*h ∧ v≠0 ∧ v≠2) :
    ∃ u, (u<2*h ∧ u≠0 ∧ u≠h) ∧ assign h u=v := by
  rcases hc with ⟨hv,hv₀,hv₂⟩
  by_cases h₁ : v=1
  · exact ⟨1,⟨by omega,by omega,by omega⟩,by simp [assign,h₁]⟩
  by_cases h₂ : v=h
  · refine ⟨h+1,⟨by omega,by omega,by omega⟩,?_⟩
    simp [assign,h₂,show h+1≠1 by omega,show h+1≠h-1 by omega] <;> omega
  by_cases h₃ : v=h+1
  · refine ⟨h-1,⟨by omega,by omega,by omega⟩,?_⟩
    simp [assign,h₃,show h-1≠1 by omega]
  by_cases h₄ : v<h
  · refine ⟨v-1,⟨by omega,by omega,by omega⟩,?_⟩
    simp [assign,show v-1≠1 by omega,show v-1≠h-1 by omega,
      show v-1≠h+1 by omega,show v-1<h by omega]
    omega
  · refine ⟨v,⟨hv,hv₀,h₂⟩,?_⟩
    simp [assign,h₁,h₃,h₄,show v≠h-1 by omega]

private theorem color_formula {h u : Nat} (hh : 3 ≤ h) (ht : u<2*h) :
    (u+assign h u)%(2*h)=
      (if u=1 then 2 else if u=h-1 then 0 else if u=h+1 then 1
        else if u<h then 2*u+1 else 2*u-2*h) := by
  unfold assign
  by_cases h₁ : u=1
  · subst u
    simp only [eq_self,if_true]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [if_neg h₁]
    by_cases h₂ : u=h-1
    · simp only [if_pos h₂]
      rw [show u+(h+1)=2*h by omega,Nat.mod_self]
    · simp only [if_neg h₂]
      by_cases h₃ : u=h+1
      · simp only [if_pos h₃]
        rw [show u+h=1+2*h by omega,Nat.add_mod,Nat.mod_self,Nat.add_zero,
          Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1<2*h)]
      · simp only [if_neg h₃]
        by_cases h₄ : u<h
        · simp only [if_pos h₄]
          rw [show u+(u+1)=2*u+1 by omega,Nat.mod_eq_of_lt (by omega : 2*u+1<2*h)]
        · simp only [if_neg h₄]
          rw [show u+u=(2*u-2*h)+2*h by omega,Nat.add_mod,Nat.mod_self,
            Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 2*u-2*h<2*h)]

theorem colors_inj {h u v : Nat} (hh : 3 ≤ h)
    (hu : u<2*h ∧ u≠0 ∧ u≠h) (hv : v<2*h ∧ v≠0 ∧ v≠h)
    (he : (u+assign h u)%(2*h)=(v+assign h v)%(2*h)) : u=v := by
  rw [color_formula hh hu.1,color_formula hh hv.1] at he
  rcases hu with ⟨hu,huz,huh⟩
  rcases hv with ⟨hv,hvz,hvh⟩
  split_ifs at he <;> omega

/-- The old diagonal/shift alignment is repaired by exchanging the
columns of the rows h−1 and h+1. All row and column slots are matched. -/
theorem antipodal_gap_two {h : Nat} (hh : 3 ≤ h) : Rainbow h 0 h 0 2 := by
  let R := Live h 0 h
  let g : R → Live h 0 2 := fun u => ⟨assign h u.val,assign_col hh u.property⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro u v he
    exact Subtype.ext (assign_inj hh u.property v.property
      (congrArg (fun z : Live h 0 2 => z.val) he))
  · intro v
    obtain ⟨u,hu,he⟩ := assign_onto hh v.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  · intro u v he
    exact Subtype.ext (colors_inj hh u.property v.property he)

private def stretch {n : Nat} (z : (ZMod n)ˣ) : ZMod n ≃ ZMod n where
  toFun a := a*(z:ZMod n)
  invFun a := a*(↑z⁻¹:ZMod n)
  left_inv a := by simp [mul_assoc]
  right_inv a := by simp [mul_assoc]

/-- Independently translating the two hole pairs is available through
TwoHoleTransport.translate; this is the common scaling part. -/
theorem antipodal_gap_two_scaled {h : Nat} (hh : 3 ≤ h) (z : (ZMod (2*h))ˣ)
    (hz : (h:ZMod (2*h))*(z:ZMod (2*h))=h) :
    Matching (·+·) (0 : ZMod (2*h)) (h : ZMod (2*h)) 0 (2*(z:ZMod (2*h))) := by
  have hm := residue_matching (h:=h) (a:=0) (b:=h) (d:=0) (e:=2)
    (by omega) (by omega) (by omega) (by omega) (antipodal_gap_two hh)
  let e := stretch z
  have hCompat (x y : ZMod (2*h)) : e (x+y)=e x+e y := by
    change (x+y)*(z:ZMod (2*h))=x*(z:ZMod (2*h))+y*(z:ZMod (2*h))
    exact add_mul _ _ _
  have ht := transport e e e e.injective hCompat hm
  simpa [e,stretch,hz] using ht

#print axioms antipodal_gap_two
#print axioms antipodal_gap_two_scaled

end DensePrime.AntipodalDistanceTwo
