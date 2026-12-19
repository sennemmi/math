import DensePrimeEvenModFourAnchorWalk
import DensePrimeEvenLadderConnectivity

/-! The actual group-table graph satisfies the entire contracted
ladder, including its zero/antipodal endpoint. -/
namespace DensePrime.EvenModFourConnected

open DensePrime.EvenModFourColours DensePrime.EvenModFourResources
open DensePrime.EvenModFourIncidence DensePrime.EvenModFourWitness
open DensePrime.IncidenceParity

def anchor (s N A : Nat) : Nat := if A=0 then 0 else 4*(s+N)-2*A

theorem parameters {s N A : Nat} (hs : 0<s) (hN : 0<N) (hA : A<N)
    (hsA : A<s) : Data (2*s) (2*N) (anchor s N A) := by
  by_cases h : A=0
  · rw [anchor,if_pos h]
    have hne : 0≠2*s := by omega
    exact ⟨by omega,by omega,by omega,by unfold H; omega,Or.inl (by omega),by simpa using hne⟩
  · rw [anchor,if_neg h]
    have e : 4*(s+N)-2*A=(2*s+2*N-2*A)+(2*s+2*N) := by omega
    have emod : (4*(s+N)-2*A)%(2*s+2*N)=2*s+2*N-2*A := by
      rw [e,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega,by omega,by omega,by unfold H; omega,Or.inr (by unfold U; omega),by rw [emod]; omega⟩

theorem anchor_even (s N A : Nat) : (anchor s N A)%2=0 := by unfold anchor; split_ifs <;> omega

theorem anchor_not_col {s N A : Nat} (hs : 0<s) (hN : 0<N) (hA : A<N) :
    anchor s N A≠2*(2*s) := by unfold anchor; split_ifs <;> omega

private theorem outside' {s N A : Nat} (D : Data (2*s) (2*N) (anchor s N A)) :
    anchor s N A<2*s ∨ 2*(s+2*N)+1<anchor s N A := by
  have h := D.outside
  have e : U (2*s) (2*N)=2*(s+2*N) := by unfold U; omega
  rwa [e] at h

theorem rung {s N A i : Nat} (hs : 0<s) (hN : 0<N) (hA : A<N)
    (hi : i<s+N) (hband : N<s+i) (hk : i≠N-A) (hN' : i≠N) :
    RowWitness s N (anchor s N A) (E s N i) (O s N i) := by
  by_cases hiN : N< i
  · apply straight_low hs hN hiN hi
    intro j hj hjS
    unfold anchor
    split_ifs <;> omega
  · let j := i+(s+N)
    have hh : 2*N<j := by dsimp [j]; omega
    have hJ : j<s+2*N := by dsimp [j]; omega
    have hJs : j≠s := by dsimp [j]; omega
    have hR : 2*(s+j)≠anchor s N A := by
      unfold anchor
      dsimp [j]
      split_ifs <;> omega
    have H' := straight_high hs hN hh hJ hJs hR
    have hmE : E s N j=E s N i := by
      unfold E j
      rw [show 2*(i+(s+N))=2*i+2*(s+N) by omega,
        Nat.add_mod (2*i) (2*(s+N)) (2*(s+N)),Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    have hmO : O s N j=O s N i := by
      unfold O j
      rw [show 2*(i+(s+N))+1=(2*i+1)+2*(s+N) by omega,
        Nat.add_mod (2*i+1) (2*(s+N)) (2*(s+N)),Nat.mod_self,Nat.add_zero,Nat.mod_mod]
    rwa [hmE,hmO] at H'

/-- In the right-heavy regime the endpoint marker A may vanish; in the
left-heavy regime the same formulas permit a separate zero equal block.
The only omitted smallest zero block has order 16 and a finite proof. -/
theorem connected {s N A : Nat} (hs : 0<s) (hN : 0<N)
    (hA : A<N) (hsA : A<s) (hd : N-s≤A)
    (regime : N<s ∨ (0<A ∧ A+3≤s) ∨ (A=0 ∧ s=N ∧ 2≤s)) :
    ∀ v, Walk (parameters hs hN hA hsA) v none := by
  let D := parameters hs hN hA hsA
  let R := anchor s N A
  let E' : Nat → Vert (2*s) (2*N) R := fun i => Z D (E s N i)
  let O' : Nat → Vert (2*s) (2*N) R := fun i => Z D (O s N i)
  have symm {x y : Vert (2*s) (2*N) R} (e : Walk D x y) : Walk D y x :=
    DensePrime.OddPathConnectivity.reach_symm e
  have tr {x y z : Vert (2*s) (2*N) R} (e : Walk D x y) (f : Walk D y z) : Walk D x z :=
    Reach.join e f
  have re (x : Vert (2*s) (2*N) R) : Walk D x x := Reach.refl x
  have fw (i : Nat) (hi : i<s+N) (hh : i≠s-1) : Walk D (O' i) (E' (i+1)) :=
    real_witness D (half hs hN hi (by omega) (anchor_even s N A) (outside' D))
  have bck : Walk D (E' N) (E' 0) :=
    EvenModFourAnchorWalk.first_in D (EvenModFourAnchors.back_anchor hs hN (outside' D))
  have mid : Walk D (E' s) (O' 0) :=
    EvenModFourAnchorWalk.first_in D (EvenModFourAnchors.middle_anchor hs hN (anchor_even s N A))
  have slope (hl : s≤2*N) : Walk D (O' N) (O' (N-1)) :=
    real_witness D (EvenModFourAnchors.right_short hs hN (anchor_even s N A) hl)
  have jump (i : Nat) (hi : i+1<s) (hb : i<2*N) : Walk D (E' i) (O' (i+1)) :=
    real_witness D (EvenModFourAnchors.jump hs hN hi hb (outside' D))
  have T : ∀ i, i<s+N → Walk D (E' 0) (E' i) ∧ Walk D (E' 0) (O' i) := by
    by_cases hRight : N<s
    · have brid : Walk D (O' N) (O' (N-1)) ∨ (N+1<s ∧ Walk D (E' N) (O' (N+1))) := by
        by_cases hl : s≤2*N
        · exact Or.inl (slope hl)
        · exact Or.inr ⟨by omega,jump N (by omega) (by omega)⟩
      exact EvenLadderConnectivity.right_heavy (Walk D) E' O' symm tr (re _)
        (k:=N-A) (by omega) (by omega) hRight fw
        (fun i hi hK hN' => real_witness D (rung hs hN hA hi (by omega) hK hN')) bck mid brid
    · rcases regime with h|⟨hA₀,hAs⟩|⟨hAz,hEq,hbig⟩
      · exact (hRight h).elim
      · have q : s<2*N := by omega
        have lng : Walk D (E' s) (E' (2*s)) :=
          EvenModFourAnchorWalk.first_out D (EvenModFourAnchors.long_anchor hs hN (anchor_even s N A) q)
        exact EvenLadderConnectivity.left_heavy (Walk D) E' O' re symm tr
          (k:=N-A) (d:=N-s) (by omega) (by omega) (by omega) (by omega) fw
          (fun i hi hd' hK hN' => real_witness D (rung hs hN hA hi (by omega) hK hN'))
          (fun i hi => jump i (by omega) (by omega)) bck mid (slope (by omega)) lng
      · have bck' : Walk D (E' s) (E' 0) := by simpa only [hEq] using bck
        have brid : Walk D (O' s) (O' (s-1)) := by simpa only [hEq] using slope (by omega)
        have T' := EvenLadderConnectivity.zero_equal_blocks (Walk D) E' O' re symm tr hbig
          (fun i hi hS => fw i (by omega) hS)
          (fun i hi₀ hi hS => real_witness D (rung hs hN hA (by omega) (by omega) (by omega) (by omega)))
          (jump 0 hbig (by omega)) bck' brid
        exact fun i hi => T' i (by omega)
  have e0 : E' 0=Z D 0 := by simp [E',E]
  have hTags (k : Nat) (hk : k<2*s+2*N) : Walk D (Z D 0) (Z D k) := by
    let i := k/2
    have hi : i<s+N := by dsimp [i]; omega
    obtain ⟨h₀,h₁⟩ := T i hi
    rw [e0] at h₀ h₁
    by_cases h : k%2=0
    · have e : E s N i=k := by
        rw [E,Nat.mod_eq_of_lt (by omega : 2*i<2*(s+N))]
        dsimp [i]
        omega
      simpa only [E',e] using h₀
    · have e : O s N i=k := by
        rw [O,Nat.mod_eq_of_lt (by omega : 2*i+1<2*(s+N))]
        dsimp [i]
        omega
      simpa only [O',e] using h₁
  have hSeam := EvenModFourAnchorWalk.seam_in D (EvenModFourAnchors.seam_anchor hs hN (anchor_even s N A))
  have hh := (T (s-1) (by omega)).2
  rw [e0] at hh
  exact connected_from_tags D (anchor_not_col hs hN hA) hTags (tr hh hSeam)

#print axioms parameters
#print axioms rung
#print axioms connected

end DensePrime.EvenModFourConnected
