import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-! The two-block Hamilton path on the even base with different endpoints
of the same parity (normalized endpoint 0). The interior colour intervals
and the seam colour are stated explicitly; no parity lift is assumed. -/
namespace DensePrime.SameParityPath

def vertex (m a b j : Nat) : Nat :=
  if j < 2*(m-a) then
    if j%2=0 then 2*(a+j/2) else 2*((b+j/2)%m)+1
  else
    let j' := j-2*(m-a)
    if j'%2=0 then 2*((b+m-1-j'/2)%m)+1 else 2*(a-1-j'/2)

theorem vertex_lt {m a b j : Nat} (hm : 0 < m) (ha : a<m) :
    vertex m a b j < 2*m := by
  unfold vertex
  split
  · split
    · omega
    · have := Nat.mod_lt (b+j/2) hm
      omega
  · dsimp only
    split
    · have := Nat.mod_lt (b+m-1-(j-2*(m-a))/2) hm
      omega
    · omega

private theorem mod_shift_onto {m b q : Nat} (hq : q<m) :
    ∃ i, i<m ∧ (b+i)%m=q := by
  let f : Fin m → Fin m := fun i => ⟨(b+i.val)%m,Nat.mod_lt _ (by omega)⟩
  have hf : Function.Injective f := by
    intro i j h
    have he : (b+i.val)%m=(b+j.val)%m := congrArg Fin.val h
    have hc : Nat.ModEq m i.val j.val := Nat.ModEq.add_left_cancel' b he
    change i.val%m=j.val%m at hc
    exact Fin.ext (by simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using hc)
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective hf ⟨q,hq⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

def path (m a b : Nat) (ha : a<m) (j : Fin (2*m)) : Fin (2*m) :=
  ⟨vertex m a b j.val,vertex_lt (by omega) ha⟩

/-- No projected vertex is repeated or omitted. -/
theorem path_bijective {m a b : Nat} (ha₀ : 0<a) (ha : a<m) :
    Function.Bijective (path m a b ha) := by
  have onto : Function.Surjective (path m a b ha) := by
    intro u
    let n := m-a
    have hu := u.isLt
    have hq : u.val/2<m := by omega
    by_cases he : u.val%2=0
    · by_cases hbig : a ≤ u.val/2
      · let j := 2*(u.val/2-a)
        have hj : j<2*n := by dsimp [j,n]; omega
        refine ⟨⟨j,by dsimp [n] at hj; omega⟩,Fin.ext ?_⟩
        change vertex m a b j=u.val
        have hev : j%2=0 := by dsimp [j]; omega
        simp only [vertex,n,if_pos hj,if_pos hev]
        dsimp [j]
        omega
      · let j := 2*n+2*(a-1-u.val/2)+1
        have hj : j<2*m := by dsimp [j,n]; omega
        have ht : j-2*n=2*(a-1-u.val/2)+1 := by dsimp [j]; omega
        have hge : ¬ j<2*n := by dsimp [j]; omega
        have hp : (j-2*n)%2≠0 := by rw [ht]; omega
        refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
        change vertex m a b j=u.val
        have hp' : (2*(a-1-u.val/2)+1)%2≠0 := by omega
        simp only [vertex,n,if_neg hge,ht,if_neg hp']
        omega
    · obtain ⟨i,hi,hmod⟩ := mod_shift_onto (b:=b) hq
      by_cases hil : i<n
      · let j := 2*i+1
        have hj : j<2*n := by dsimp [j]; omega
        have hp : j%2≠0 := by dsimp [j]; omega
        have hd : j/2=i := by dsimp [j]; omega
        refine ⟨⟨j,by dsimp [n] at hj; omega⟩,Fin.ext ?_⟩
        change vertex m a b j=u.val
        simp only [vertex,n,if_pos hj,if_neg hp,hd,hmod]
        omega
      · let j := 2*n+2*(m-1-i)
        have hj : j<2*m := by dsimp [j,n] at ⊢ hil; omega
        have hd : (j-2*n)/2=m-1-i := by dsimp [j]; omega
        have hp : (j-2*n)%2=0 := by dsimp [j]; omega
        have hge : ¬ j<2*n := by dsimp [j]; omega
        have hb : b+m-1-(m-1-i)=b+i := by omega
        refine ⟨⟨j,hj⟩,Fin.ext ?_⟩
        change vertex m a b j=u.val
        simp only [vertex,n,if_neg hge,if_pos hp,hd,hb,hmod]
        omega
  classical
  let inv : Fin (2*m) → Fin (2*m) := fun x => Classical.choose (onto x)
  have hinv (x : Fin (2*m)) : path m a b ha (inv x)=x :=
    Classical.choose_spec (onto x)
  have hi : Function.Injective inv := by
    intro i j e
    exact (hinv i).symm.trans ((congrArg (path m a b ha) e).trans (hinv j))
  have ht := Finite.surjective_of_injective hi
  refine ⟨?_,onto⟩
  intro i j e
  obtain ⟨u,hu⟩ := ht i
  obtain ⟨v,hv⟩ := ht j
  rw [← hu,← hv,hinv,hinv] at e
  exact hu.symm.trans ((congrArg inv e).trans hv)

theorem endpoints {m a b : Nat} (ha₀ : 0<a) (ha : a<m) :
    vertex m a b 0=2*a ∧ vertex m a b (2*m-1)=0 := by
  have h₀ : 0<2*(m-a) := by omega
  have ha' : (2*m-1)-2*(m-a)=2*a-1 := by omega
  have hend : ¬ 2*m-1<2*(m-a) := by omega
  have ho : (2*a-1)%2≠0 := by omega
  constructor
  · simp [vertex,h₀]
  · simp only [vertex,if_neg hend,ha',if_neg ho]
    omega

private theorem odd_colour {m s t u : Nat} (hm : 0<m) (he : Nat.ModEq m (s+t) u) :
    (2*s+2*t+1)%(2*m)=2*(u%m)+1 := by
  have hu := Nat.mod_lt u hm
  have hh := (Nat.ModEq.mul_left' 2 (he.trans (Nat.mod_modEq u m).symm)).add_right 1
  change (2*(s+t)+1)%(2*m)=(2*(u%m)+1)%(2*m) at hh
  rw [Nat.mod_eq_of_lt (by omega : 2*(u%m)+1<2*m)] at hh
  simpa only [show 2*(s+t)+1=2*s+2*t+1 by omega] using hh

theorem first_block_colours {m a b j : Nat} (ha : a<m) (hj : j+1<2*(m-a)) :
    (vertex m a b j+vertex m a b (j+1))%(2*m)=2*((a+b+j)%m)+1 := by
  have hm : 0<m := by omega
  have hj₀ : j<2*(m-a) := by omega
  by_cases h : j%2=0
  · have hs : (j+1)%2≠0 := by omega
    simp only [vertex,if_pos hj,if_pos hj₀,if_pos h,if_neg hs]
    apply odd_colour hm
    have he := (Nat.ModEq.refl (a+j/2)).add (Nat.mod_modEq (b+(j+1)/2) m)
    rwa [show a+j/2+(b+(j+1)/2)=a+b+j by omega] at he
  · have hs : (j+1)%2=0 := by omega
    simp only [vertex,if_pos hj,if_pos hj₀,if_neg h,if_pos hs]
    rw [show 2*((b+j/2)%m)+1+2*(a+(j+1)/2)=
      2*(a+(j+1)/2)+2*((b+j/2)%m)+1 by omega]
    apply odd_colour hm
    have he := (Nat.ModEq.refl (a+(j+1)/2)).add (Nat.mod_modEq (b+j/2) m)
    rwa [show a+(j+1)/2+(b+j/2)=a+b+j by omega] at he

theorem seam_colour {m a b : Nat} (ha₀ : 0<a) (ha : a<m) :
    (vertex m a b (2*(m-a)-1)+vertex m a b (2*(m-a)))%(2*m) =
      2*((2*b+(m-a)-1)%m) := by
  let n := m-a
  have hm : 0<m := by omega
  have hn : 0<n := by dsimp [n]; omega
  have hs : 2*n-1<2*n := by omega
  have hneg : ¬ 2*n<2*n := Nat.lt_irrefl _
  have ho : (2*n-1)%2≠0 := by omega
  have hf : (2*n-1)/2=n-1 := by omega
  change (vertex m a b (2*n-1)+vertex m a b (2*n))%(2*m)=_
  simp only [vertex,n,if_pos hs,if_neg hneg,if_neg ho,hf,Nat.sub_self,Nat.zero_mod,
    if_true,Nat.zero_div,Nat.sub_zero]
  have hmod : Nat.ModEq m ((b+(n-1))%m+(b+m-1)%m+1) (2*b+n-1) := by
    have he := ((Nat.mod_modEq (b+(n-1)) m).add (Nat.mod_modEq (b+m-1) m)).add_right 1
    have hei : b+(n-1)+(b+m-1)+1=(2*b+n-1)+m := by omega
    rw [hei] at he
    have hzero : Nat.ModEq m m 0 := by simp [Nat.ModEq]
    exact he.trans (by simpa only [Nat.add_zero] using
      (Nat.ModEq.refl (2*b+n-1)).add hzero)
  have hmul := Nat.ModEq.mul_left' 2 (hmod.trans (Nat.mod_modEq (2*b+n-1) m).symm)
  have hlt : 2*((2*b+n-1)%m)<2*m := by
    have := Nat.mod_lt (2*b+n-1) hm
    omega
  have hp : 2*((b+(n-1))%m)+1 + (2*((b+m-1)%m)+1) =
      2*(((b+(n-1))%m)+((b+m-1)%m)+1) := by omega
  change (2*((b+(n-1))%m)+1 + (2*((b+m-1)%m)+1))%(2*m) =
    2*((2*b+n-1)%m)
  rw [hp]
  change (2*(((b+(n-1))%m)+((b+m-1)%m)+1))%(2*m) =
    (2*((2*b+n-1)%m))%(2*m) at hmul
  simpa only [Nat.mod_eq_of_lt hlt] using hmul

/-- Odd colours of the second segment, in decreasing order. The
extra multiple of m keeps the natural representative nonnegative. -/
theorem second_block_colours {m a b i : Nat} (ha₀ : 0<a) (ha : a<m)
    (hi : i+1<2*a) :
    (vertex m a b (2*(m-a)+i)+vertex m a b (2*(m-a)+i+1))%(2*m) =
      2*((a+b+2*m-2-i)%m)+1 := by
  have hm : 0<m := by omega
  let n := m-a
  have hq : ¬ 2*n+i<2*n := by omega
  have hq' : ¬ 2*n+i+1<2*n := by omega
  have hi₀ : 2*n+i-2*n=i := by omega
  have hi₁ : 2*n+i+1-2*n=i+1 := by omega
  have hm0 : Nat.ModEq m 0 m := by simp [Nat.ModEq]
  have hshift : Nat.ModEq m (a+b+m-2-i) (a+b+2*m-2-i) := by
    have h := (Nat.ModEq.refl (a+b+m-2-i)).add hm0
    rw [Nat.add_zero, show a+b+m-2-i+m=a+b+2*m-2-i by omega] at h
    exact h
  change (vertex m a b (2*n+i)+vertex m a b (2*n+i+1))%(2*m)=_
  simp only [vertex,n,if_neg hq,if_neg hq',hi₀,hi₁]
  by_cases he : i%2=0
  · have ho : (i+1)%2≠0 := by omega
    simp only [if_pos he,if_neg ho]
    rw [show 2*((b+m-1-i/2)%m)+1+2*(a-1-(i+1)/2) =
      2*(a-1-(i+1)/2)+2*((b+m-1-i/2)%m)+1 by omega]
    apply odd_colour hm
    have h := (Nat.ModEq.refl (a-1-(i+1)/2)).add (Nat.mod_modEq (b+m-1-i/2) m)
    rw [show a-1-(i+1)/2+(b+m-1-i/2)=a+b+m-2-i by omega] at h
    exact h.trans hshift
  · have ho : (i+1)%2=0 := by omega
    simp only [if_neg he,if_pos ho]
    apply odd_colour hm
    have h := (Nat.ModEq.refl (a-1-i/2)).add (Nat.mod_modEq (b+m-1-(i+1)/2) m)
    rw [show a-1-i/2+(b+m-1-(i+1)/2)=a+b+m-2-i by omega] at h
    exact h.trans hshift

#print axioms path_bijective
#print axioms endpoints
#print axioms first_block_colours
#print axioms seam_colour
#print axioms second_block_colours

end DensePrime.SameParityPath
