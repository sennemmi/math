import Mathlib.Logic.Relation
import Mathlib.Tactic.SplitIfs
import Lean.Elab.Tactic.Omega

/-! Row/column graph for the equal projected gaps on the base of order
(2m) with (m) even. These results verify the rotation, its inverse,
both directed components, and the shared-colour bridge. -/
namespace DensePrime.EvenEqualRotation

/-- Cyclic rotation of the even ascending / odd descending interval. -/
def sigma (m a x : Nat) : Nat :=
  if x<a ∨ a+m<x then x
  else if x=a+m then x-1
  else if (x-a)%2=0 then x+2
  else if x=a+1 then a
  else x-2

def sigmaInv (m a x : Nat) : Nat :=
  if x<a ∨ a+m<x then x
  else if x=a then x+1
  else if (x-a)%2=0 then x-2
  else if x=a+m-1 then x+1
  else x+2

theorem sigma_lt {m a x : Nat} (hm : m%2=0) (ha : a<m) (hx : x<2*m) :
    sigma m a x<2*m := by
  unfold sigma
  split_ifs <;> omega

theorem sigma_fixed_zero {m a : Nat} (ha : 0<a) : sigma m a 0=0 := by
  simp [sigma,ha]

theorem sigmaInv_sigma {m a x : Nat} (hm : 4≤m) (he : m%2=0) :
    sigmaInv m a (sigma m a x)=x := by
  unfold sigma sigmaInv
  split_ifs <;> omega

theorem sigma_sigmaInv {m a x : Nat} (hm : 4≤m) (he : m%2=0) :
    sigma m a (sigmaInv m a x)=x := by
  unfold sigma sigmaInv
  split_ifs <;> omega

/-- Natural successor on the projected board with the point a skipped. -/
def pc (m a x : Nat) : Nat :=
  if x+1=2*m then 0 else if x+1=a then x+2 else x+1

def pr (m a x : Nat) : Nat :=
  if x=0 then 2*m-1 else if x=a+1 then x-2 else x-1

theorem pc_lt {m a x : Nat} (ha : a<m) (hx : x<2*m) :
    pc m a x<2*m := by
  unfold pc
  split_ifs <;> omega

theorem pc_avoids {m a x : Nat} (ha : 0<a) (ha' : a<m) (hx : x<2*m) :
    pc m a x≠a := by
  unfold pc
  split_ifs <;> omega

theorem pr_pc {m a x : Nat} (ha : 0<a) (ha' : a<m) (hx : x<2*m) (hx' : x≠a) :
    pr m a (pc m a x)=x := by
  by_cases htop : x+1=2*m
  · rw [pc,if_pos htop,pr,if_pos rfl]
    omega
  · by_cases hskip : x+1=a
    · have h₀ : x+2≠0 := by omega
      have h₁ : x+2=a+1 := by omega
      rw [pc,if_neg htop,if_pos hskip,pr,if_neg h₀,if_pos h₁]
      omega
    · have h₀ : x+1≠0 := by omega
      have h₁ : x+1≠a+1 := by omega
      rw [pc,if_neg htop,if_neg hskip,pr,if_neg h₀,if_neg h₁]
      omega

theorem pc_pr {m a x : Nat} (ha : 0<a) (ha' : a<m) (hx : x<2*m) (hx' : x≠a) :
    pc m a (pr m a x)=x := by
  unfold pr pc
  split_ifs <;> omega

/-- After merging the two copies of each row, this is one shared-column
link, directed from its second-layer source to its first-layer source. -/
def Next (m a x y : Nat) : Prop :=
  x<2*m ∧ x≠a ∧ pc m a x≠0 ∧ sigmaInv m a (pc m a x)=y

private theorem prefix_step {m a x : Nat} (ha : a<m) (hx : x+1<a) :
    Next m a x (x+1) := by
  have h₂ : x+1≠2*m := by omega
  have h₃ : x+1≠a := by omega
  refine ⟨by omega,by omega,by simp [pc,h₂,h₃],?_⟩
  simp [pc,h₂,h₃,sigmaInv,hx]

private theorem entering {m a : Nat} (hm : 4≤m) (ha : 0<a) (ha' : a<m) :
    Next m a (a-1) (a+3) := by
  have hpc : pc m a (a-1)=a+1 := by
    unfold pc
    split_ifs <;> omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  rw [hpc]
  unfold sigmaInv
  split_ifs <;> omega

private theorem odd_step {m a d : Nat} (he : m%2=0) (ha : a<m)
    (hd : 3≤d) (hd' : d<m) (ho : d%2=1) :
    Next m a (a+d) (a+d-1) := by
  have hpc : pc m a (a+d)=a+d+1 := by
    unfold pc
    split_ifs <;> omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  rw [hpc]
  unfold sigmaInv
  split_ifs <;> omega

private theorem even_step {m a d : Nat} (ha : a<m)
    (hd : 2≤d) (hd' : d+2<m) (he : d%2=0) :
    Next m a (a+d) (a+d+3) := by
  have hpc : pc m a (a+d)=a+d+1 := by
    unfold pc
    split_ifs <;> omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  rw [hpc]
  unfold sigmaInv
  split_ifs <;> omega

private theorem exiting {m a : Nat} (hm : 4≤m) (he : m%2=0) (ha : a<m) :
    Next m a (a+m-2) (a+m) := by
  have hpc : pc m a (a+m-2)=a+m-1 := by
    unfold pc
    split_ifs <;> omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  rw [hpc]
  unfold sigmaInv
  split_ifs <;> omega

private theorem suffix_step {m a x : Nat} (hx : a+m≤x) (hx' : x+1<2*m) :
    Next m a x (x+1) := by
  have hpc : pc m a x=x+1 := by
    unfold pc
    split_ifs <;> omega
  have hgt : a+m<x+1 := by omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  simp [hpc,sigmaInv,hgt]

theorem short_edge {m a : Nat} (hm : 4≤m) (ha : 0<a) (ha' : a<m) :
    Next m a (a+1) a := by
  have hpc : pc m a (a+1)=a+2 := by
    unfold pc
    split_ifs <;> omega
  refine ⟨by omega,by omega,by rw [hpc]; omega,?_⟩
  rw [hpc]
  unfold sigmaInv
  split_ifs <;> omega

/-- Every row other than the two in the short component lies on the
main directed path, starting at row zero. -/
theorem main_path {m a x : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ha' : a<m) (hx : x<2*m) (hx₀ : x≠a) (hx₁ : x≠a+1) :
    Relation.ReflTransGen (Next m a) 0 x := by
  let R : Nat → Prop := fun y => Relation.ReflTransGen (Next m a) 0 y
  have pref (i : Nat) (hi : i<a) : R i := by
    induction i with
    | zero => exact .refl
    | succ n ih =>
      exact (ih (by omega)).tail (prefix_step ha' hi)
  have three : R (a+3) := (pref (a-1) (by omega)).tail (entering hm ha ha')
  have odd (j : Nat) (hj : 2*j+3<m) : R (a+(2*j+3)) := by
    induction j with
    | zero => exact three
    | succ j ih =>
      have hlo : 2*j+3<m := by omega
      have hs := (ih hlo).tail (odd_step (d:=2*j+3) he ha' (by omega) hlo (by omega))
      have e : a+(2*j+3)-1=a+(2*j+2) := by omega
      rw [e] at hs
      have H := hs.tail (even_step (d:=2*j+2) ha' (by omega) (by omega) (by omega))
      rw [show a+(2*j+2)+3=a+(2*(j+1)+3) by omega] at H
      exact H
  have mid (d : Nat) (hd₀ : 2≤d) (hd₁ : d<m) : R (a+d) := by
    by_cases h : d%2=0
    · let k := (d-2)/2
      have hk : 2*k+3=d+1 := by dsimp [k]; omega
      have hd : d+1<m := by omega
      have ho := odd k (by omega)
      rw [hk] at ho
      have H := ho.tail (odd_step (d:=d+1) he ha' (by omega) hd (by omega))
      rw [show a+(d+1)-1=a+d by omega] at H
      exact H
    · let k := (d-3)/2
      have hk : 2*k+3=d := by dsimp [k]; omega
      have H := odd k (by omega)
      rwa [hk] at H
  have hm' : a+(m-2)=a+m-2 := by omega
  have endMid : R (a+m) := by
    have H := mid (m-2) (by omega) (by omega)
    rw [hm'] at H
    exact H.tail (exiting hm he ha')
  have suf (j : Nat) (hj : a+m+j<2*m) : R (a+m+j) := by
    induction j with
    | zero => exact endMid
    | succ j ih =>
      exact (ih (by omega)).tail (suffix_step (by omega) (by omega))
  change R x
  by_cases hl : x<a
  · exact pref x hl
  by_cases hh : x<a+m
  · have ex : a+(x-a)=x := by omega
    have H := mid (x-a) (by omega) (by omega)
    rwa [ex] at H
  · have ex : a+m+(x-(a+m))=x := by omega
    have H := suf (x-(a+m)) (by omega)
    rwa [ex] at H

/-- The two second-layer source rows give the same odd colour,
including the wrap to column zero at the exceptional prime 17. -/
theorem shared_colour {m a : Nat} (hm : 4≤m) (ha : 0<a) (ha' : a+2≤m) :
    ((a+1)+pc m a (a+1))%(2*m)=
      ((a+1+m)+pc m a (a+1+m))%(2*m) := by
  have h₁ : pc m a (a+1)=a+2 := by unfold pc; split_ifs <;> omega
  by_cases h : a+2=m
  · have h₂ : pc m a (a+1+m)=0 := by
      rw [pc,if_pos (show a+1+m+1=2*m by omega)]
    rw [h₁,h₂,show a+1+(a+2)=a+1+m+0 by omega]
  · have h₂ : pc m a (a+1+m)=a+2+m := by unfold pc; split_ifs <;> omega
    rw [h₁,h₂,show a+1+m+(a+2+m)=(a+1+(a+2))+2*m by omega]
    rw [Nat.add_mod (a+1+(a+2)) (2*m) (2*m),Nat.mod_self] <;>
      simp only [Nat.add_zero,Nat.mod_mod]

#print axioms sigmaInv_sigma
#print axioms sigma_sigmaInv
#print axioms pr_pc
#print axioms pc_pr
#print axioms main_path
#print axioms short_edge
#print axioms shared_colour

end DensePrime.EvenEqualRotation
