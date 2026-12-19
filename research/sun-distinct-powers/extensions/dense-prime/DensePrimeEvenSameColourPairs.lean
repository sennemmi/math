import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

/-! Odd colour labels of the two-block path in an even cyclic base.
The path edge indices exclude the single even seam, and odd labels
are obtained by reducing an almost-complete interval modulo m. -/
namespace DensePrime.EvenSameColourPairs

def OddEdge (m n i : Nat) : Prop := i<2*m-1 ∧ i≠2*n-1

def coordinate (m n i : Nat) : Nat :=
  if i<2*n-1 then 2*(m-n)+i else 2*m-2-i

def Alone (m n i : Nat) : Prop :=
  OddEdge m n i ∧ ∀ j, OddEdge m n j →
    Nat.ModEq m (coordinate m n i) (coordinate m n j) → i=j

def Crosses (m n c : Nat) : Prop :=
  ∃ i j, OddEdge m n i ∧ OddEdge m n j ∧ i<c ∧ c≤j ∧
    Nat.ModEq m (coordinate m n i) (coordinate m n j)

def HasFreeOnBoth (m n c : Nat) : Prop :=
  ∃ i j, i<c ∧ c≤j ∧ Alone m n i ∧ Alone m n j

theorem coordinate_range {m n i : Nat} (hn : 0<n) (hN : n<m) (hi : OddEdge m n i) :
    coordinate m n i<2*m-1 ∧ coordinate m n i≠2*(m-n)-1 := by
  rcases hi with ⟨hi,hseam⟩
  unfold coordinate
  split <;> omega

theorem coordinate_inj {m n i j : Nat} (hn : 0<n) (hN : n<m)
    (hi : OddEdge m n i) (hj : OddEdge m n j)
    (he : coordinate m n i=coordinate m n j) : i=j := by
  rcases hi with ⟨hi,his⟩
  rcases hj with ⟨hj,hjs⟩
  unfold coordinate at he
  split at he <;> split at he <;> omega

private theorem mod_reduce {m i : Nat} (hi : i<2*m) :
    i%m=if i<m then i else i-m := by
  by_cases h : i<m
  · rw [if_pos h,Nat.mod_eq_of_lt h]
  · rw [if_neg h]
    have hlt : i-m<m := by omega
    have he : i=(i-m)+m := by omega
    calc
      i%m=((i-m)+m)%m := congrArg (fun z => z%m) he
      _=i-m := by rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hlt]

private theorem period {m x y : Nat} (hx : x<2*m) (hy : y<2*m)
    (he : Nat.ModEq m x y) : y=x ∨ y=x+m ∨ x=y+m := by
  change x%m=y%m at he
  rw [mod_reduce hx,mod_reduce hy] at he
  split at he <;> split at he <;> omega

/-- Exact crossing-or-two-free statement when the increasing block is
at least as long as the decreasing block. -/
theorem ordered_cut {m n c : Nat} (hn : 0<n) (hN : n<m) (hmn : m≤2*n)
    (hc₀ : 0<c) (hc₁ : c<2*m-1) : Crosses m n c ∨ HasFreeOnBoth m n c := by
  let i := 2*n-m
  have hlast : OddEdge m n (2*m-2) := ⟨by omega,by omega⟩
  have hlastCol : coordinate m n (2*m-2)=0 := by
    unfold coordinate
    rw [if_neg (by omega)]
    omega
  have hi : OddEdge m n i := ⟨by dsimp [i]; omega,by dsimp [i]; omega⟩
  have hiCol : coordinate m n i=m := by
    unfold coordinate
    rw [if_pos (by dsimp [i]; omega)]
    dsimp [i]
    omega
  by_cases he : i<c
  · exact Or.inl ⟨i,2*m-2,hi,hlast,he,by omega,
      by rw [hiCol,hlastCol]; exact Nat.modulus_modEq_zero⟩
  · have hc : c≤i := by omega
    by_cases hbig : m+2≤2*n
    · let u := 2*(m-n)
      have h₀ : coordinate m n 0=u := by simp [coordinate,u,show 0<2*n-1 by omega]
      have h₁ : coordinate m n m=u+m := by simp [coordinate,u,show m<2*n-1 by omega]
      have hmod : Nat.ModEq m u (u+m) := by
        simpa only [Nat.add_zero] using (Nat.modulus_modEq_zero (n:=m)).symm.add_left u
      exact Or.inl ⟨0,m,⟨by omega,by omega⟩,⟨by omega,by omega⟩,hc₀,
        by dsimp [i] at hc; omega,by rwa [h₀,h₁]⟩
    · have hh : 2*n=m+1 := by dsimp [i] at hc; omega
      have hcEq : c=1 := by dsimp [i] at hc; omega
      have h₀ : OddEdge m n 0 := ⟨by omega,by omega⟩
      have h₁ : OddEdge m n (m-1) := ⟨by omega,by omega⟩
      have h₀' : coordinate m n 0=m-1 := by
        unfold coordinate
        rw [if_pos (by omega)]
        omega
      have h₁' : coordinate m n (m-1)=2*m-2 := by
        unfold coordinate
        rw [if_pos (by omega)]
        omega
      have single₀ : Alone m n 0 := by
        refine ⟨h₀,?_⟩
        intro j hj heq
        have ⟨hj₀,hj₁⟩ := coordinate_range hn hN hj
        rcases period (by omega : coordinate m n 0<2*m) (by omega : coordinate m n j<2*m) heq with H|H|H
        · exact coordinate_inj hn hN h₀ hj H.symm
        · omega
        · omega
      have single₁ : Alone m n (m-1) := by
        refine ⟨h₁,?_⟩
        intro j hj heq
        have ⟨hj₀,hj₁⟩ := coordinate_range hn hN hj
        rcases period (by omega : coordinate m n (m-1)<2*m) (by omega : coordinate m n j<2*m) heq with H|H|H
        · exact coordinate_inj hn hN h₁ hj H.symm
        · omega
        · omega
      exact Or.inr ⟨0,m-1,hc₀,by omega,single₀,single₁⟩

def reverse (m i : Nat) : Nat := 2*m-2-i

theorem reverse_edge {m n i : Nat} (hn : 0<n) (hN : n<m) (hi : OddEdge m n i) :
    OddEdge m (m-n) (reverse m i) := by
  rcases hi with ⟨hi,hs⟩
  unfold OddEdge reverse
  omega

theorem reverse_reverse {m i : Nat} (hi : i<2*m-1) : reverse m (reverse m i)=i := by
  unfold reverse
  omega

/-- Reversal interchanges the blocks, and shifts every odd label by the
same `2*n` modulo m. Thus all pairings and singleton claims reverse. -/
theorem reverse_coordinate {m n i : Nat} (hn : 0<n) (hN : n<m) (hi : OddEdge m n i) :
    Nat.ModEq m (coordinate m (m-n) (reverse m i)) (coordinate m n i+2*n) := by
  rcases hi with ⟨hi,hs⟩
  by_cases hfirst : i<2*n-1
  · have he : ¬ reverse m i<2*(m-n)-1 := by unfold reverse; omega
    unfold coordinate
    rw [if_neg he,if_pos hfirst]
    have hh : 2*m-2-reverse m i=i := by unfold reverse; omega
    rw [hh,show 2*(m-n)+i+2*n=i+2*m by omega]
    have hzero : Nat.ModEq m (2*m) 0 := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m 2)
    simpa only [Nat.add_zero] using hzero.symm.add_left i
  · have he : reverse m i<2*(m-n)-1 := by unfold reverse; omega
    unfold coordinate reverse at *
    rw [if_pos he,if_neg hfirst]
    rw [show 2*(m-(m-n))+(2*m-2-i)=(2*m-2-i)+2*n by omega]

private theorem reverse_pair {m n i j : Nat} (hn : 0<n) (hN : n<m)
    (hi : OddEdge m n i) (hj : OddEdge m n j) :
    Nat.ModEq m (coordinate m (m-n) (reverse m i)) (coordinate m (m-n) (reverse m j)) ↔
      Nat.ModEq m (coordinate m n i) (coordinate m n j) := by
  have h₁ := reverse_coordinate hn hN hi
  have h₂ := reverse_coordinate hn hN hj
  constructor
  · intro he
    exact Nat.ModEq.add_right_cancel' (2*n) (h₁.symm.trans (he.trans h₂))
  · intro he
    exact h₁.trans ((he.add_right (2*n)).trans h₂.symm)

/-- Every interior cut either has a colour crossing it, or both sides
contain an actual singleton odd colour. Applies in both orientations. -/
theorem cut {m n c : Nat} (hn : 0<n) (hN : n<m) (hc₀ : 0<c) (hc₁ : c<2*m-1) :
    Crosses m n c ∨ HasFreeOnBoth m n c := by
  by_cases hmn : m≤2*n
  · exact ordered_cut hn hN hmn hc₀ hc₁
  · have hN' : 0<m-n := by omega
    have hn' : m-n<m := by omega
    have hnn : m-(m-n)=n := by omega
    have rev (i : Nat) (hi : OddEdge m (m-n) i) : OddEdge m n (reverse m i) := by
      simpa only [hnn] using reverse_edge hN' hn' hi
    have single (i : Nat) (hi : Alone m (m-n) i) : Alone m n (reverse m i) := by
      refine ⟨rev i hi.1,?_⟩
      intro j hj he
      have hre : reverse m (reverse m j)=j := reverse_reverse hj.1
      have H := (reverse_pair hN' hn' hi.1 (reverse_edge hn hN hj)).mp (by
        simpa only [hnn,hre] using he)
      have h := congrArg (reverse m) (hi.2 (reverse m j) (reverse_edge hn hN hj) H)
      rwa [hre] at h
    rcases ordered_cut (c:=2*m-1-c) hN' hn' (by omega : m≤2*(m-n))
      (by omega) (by omega) with h | h
    · obtain ⟨i,j,hi,hj,hci,hcj,he⟩ := h
      have h := ((reverse_pair hN' hn' hi hj).2 he).symm
      rw [hnn] at h
      exact Or.inl ⟨reverse m j,reverse m i,rev j hj,rev i hi,
        by unfold reverse; omega,
        by unfold reverse; omega,h⟩
    · obtain ⟨i,j,hci,hcj,hi,hj⟩ := h
      exact Or.inr ⟨reverse m j,reverse m i,
        by unfold reverse; omega,
        by unfold reverse; omega,single j hj,single i hi⟩

#print axioms coordinate_range
#print axioms coordinate_inj
#print axioms reverse_coordinate
#print axioms cut

end DensePrime.EvenSameColourPairs
