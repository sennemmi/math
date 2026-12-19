import Mathlib.Data.Nat.ModEq
import Lean.Elab.Tactic.Omega

/-! Arithmetic of the seam and the two balance labels in the half-length
same-parity path. No connectivity or lift is asserted. -/
namespace DensePrime.EvenSeamChoice

def Seam (m n a b : Nat) : Prop := (2*b+(n-1+a))%m = 0

private theorem twice_residue_zero (k x : Nat) :
    (2*x)%(2*k)=0 ↔ x%k=0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨q,hq⟩
    rw [Nat.mul_assoc] at hq
    exact ⟨q,by omega⟩
  · rintro ⟨q,hq⟩
    exact ⟨q,by rw [Nat.mul_assoc,hq]⟩

private theorem shift_mod (m x : Nat) : (x+m)%m=x%m := by
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]

private theorem two_bounded_residues {k b r : Nat} (hk : 0<k)
    (hb : b<2*k) (hr : r<k) : b%k=r ↔ b=r ∨ b=r+k := by
  by_cases hb₀ : b<k
  · rw [Nat.mod_eq_of_lt hb₀]
    omega
  · have hm : b%k=b-k := by
      calc
        b%k = ((b-k)+k)%k := congrArg (fun x => x%k) (by omega)
        _ = b-k := (shift_mod k (b-k)).trans (Nat.mod_eq_of_lt (by omega))
    rw [hm]
    omega

private theorem neg_residue {k : Nat} (hk : 0<k) (x : Nat) :
    ∃ r, r<k ∧ ∀ b, (b+x)%k=0 ↔ b%k=r := by
  let t := x%k
  have ht : t<k := Nat.mod_lt x hk
  let r := if t=0 then 0 else k-t
  refine ⟨r, ?_, ?_⟩
  · dsimp [r]
    split <;> omega
  · intro b
    let w := b%k
    have hw : w<k := Nat.mod_lt b hk
    have h0 : (b+x)%k = (w+t)%k := Nat.add_mod b x k
    rw [h0]
    change (w+t)%k=0 ↔ w=r
    by_cases ht₀ : t=0
    · simp [r, ht₀, Nat.mod_eq_of_lt hw]
    · have hd : r=k-t := if_neg ht₀
      rw [hd, two_bounded_residues hk (by omega : w+t<2*k) hk]
      omega

theorem even_exact {m n a : Nat} (hm : 0<m) (he : m%2=0)
    (ht : (n-1+a)%2=0) :
    ∃ b : Fin m, b.val < m/2 ∧
      ∀ v : Fin m, Seam m n a v.val ↔ v.val=b.val ∨ v.val=b.val+m/2 := by
  let k := m/2
  let x := (n-1+a)/2
  have hm' : m=2*k := by dsimp [k]; omega
  have hx : n-1+a=2*x := by dsimp [x]; omega
  have hk : 0<k := by omega
  obtain ⟨r,hr,hs⟩ := neg_residue hk x
  refine ⟨⟨r,by omega⟩,hr,?_⟩
  intro v
  have hv : v.val < 2*k := by have := v.isLt; omega
  change (2*v.val+(n-1+a))%m=0 ↔ v.val=r ∨ v.val=r+k
  have heq : (2*v.val+(n-1+a))%m=0 ↔ (v.val+x)%k=0 := by
    let u := v.val
    change (2*u+(n-1+a))%m=0 ↔ (u+x)%k=0
    have hh (z : Nat) : z%m=z%(2*k) := congrArg (fun d : Nat => z%d) hm'
    rw [hx, show 2*u+2*x=2*(u+x) by omega, hh, twice_residue_zero]
  exact heq.trans ((hs v.val).trans (two_bounded_residues hk hv hr))

theorem odd_exists {m n a : Nat} (hm : m%2=1) :
    ∃ b : Fin m, Seam m n a b.val := by
  let t := n-1+a
  let e := if t%2=0 then 0 else m
  have he : (t+e)%2=0 := by
    dsimp [e]
    split <;> omega
  let x := (t+e)/2
  have hx : t+e=2*x := by dsimp [x]; omega
  have hm₀ : 0<m := by omega
  obtain ⟨r,hr,hs⟩ := neg_residue hm₀ x
  have hrx := (hs r).mpr (Nat.mod_eq_of_lt hr)
  have hz : (2*(r+x))%m=0 := by
    rw [Nat.mul_mod, hrx, Nat.mul_zero, Nat.zero_mod]
  have hz' : (2*r+t+e)%m=0 := by
    rw [show 2*r+t+e=2*(r+x) by omega]
    exact hz
  refine ⟨⟨r,hr⟩,?_⟩
  change (2*r+t)%m=0
  by_cases ht : t%2=0
  · simpa [e,ht] using hz'
  · simpa [e,ht,shift_mod] using hz'

def omitted (m n a b : Nat) : Nat := 2*((n+b+a+m-1)%m)+1
def balanceLabel (m n a b : Nat) : Nat := (2*omitted m n a b+2*m)%(4*m)

private theorem residue_half_turn {k x y : Nat} (hk : 0<k)
    (hy : y=x+k) :
    y%(2*k)=x%(2*k)+k ∨ x%(2*k)=y%(2*k)+k := by
  subst y
  let r := x%(2*k)
  have hr : r<2*k := Nat.mod_lt _ (by omega)
  have he : (x+k)%(2*k)=(r+k)%(2*k) := by
    rw [Nat.add_mod x k (2*k), Nat.mod_eq_of_lt (show k<2*k by omega)]
  rw [he]
  change (r+k)%(2*k)=r+k ∨ r=(r+k)%(2*k)+k
  by_cases h : r<k
  · exact Or.inl (Nat.mod_eq_of_lt (by omega))
  · right
    have he' : r+k=(r-k)+2*k := by omega
    have hh : (r+k)%(2*k)=r-k :=
      (congrArg (fun i => i%(2*k)) he').trans
        ((shift_mod _ _).trans (Nat.mod_eq_of_lt (by omega)))
    rw [hh]
    omega

theorem omitted_half_turn {m n a b : Nat} (hm : 0<m) (he : 2*n=m) :
    omitted m n a (b+n)=omitted m n a b+m ∨
      omitted m n a b=omitted m n a (b+n)+m := by
  have hh := residue_half_turn (k := n) (x := n+b+a+m-1)
    (y := n+(b+n)+a+m-1) (by omega) (by omega)
  rw [he] at hh
  unfold omitted
  rcases hh with hh | hh <;> omega

/-- The known low residue is the sum of the two projected endpoints.
The second endpoint here is written before reduction modulo 2*m. -/
theorem omitted_low_label {m n a b : Nat} (hm : 0<m) (he : 2*n=m)
    (hs : Seam m n a b) :
    Nat.ModEq (2*m) (2*omitted m n a b) (a+(a+2*(m-n))) := by
  let w := n+b+a+m-1
  have hw : Nat.ModEq (2*m) (2*(w%m)+1) (2*w+1) :=
    (Nat.ModEq.mul_left' 2 (Nat.mod_modEq w m)).add_right 1
  have hw' : Nat.ModEq (2*m) (2*omitted m n a b) (4*w+2) := by
    change Nat.ModEq (2*m) (2*(2*(w%m)+1)) (4*w+2)
    rw [show 2*(2*(w%m)+1)=(2*(w%m)+1)+(2*(w%m)+1) by omega,
      show 4*w+2=(2*w+1)+(2*w+1) by omega]
    exact hw.add hw
  have hzero : Nat.ModEq m (2*b+(n-1+a)) 0 := by
    change (2*b+(n-1+a))%m=0%m
    simpa only [Seam, Nat.zero_mod] using hs
  have hz₂ : Nat.ModEq (2*m) (2*(2*b+(n-1+a))) 0 := by
    simpa only [Nat.mul_zero] using Nat.ModEq.mul_left' 2 hzero
  have hz4 : Nat.ModEq (2*m) (4*m) 0 := by
    change (4*m)%(2*m)=0%(2*m)
    rw [show 4*m=(2*m)+(2*m) by omega, shift_mod, Nat.mod_self, Nat.zero_mod]
  have hnorm : 4*w+2=(a+(a+2*(m-n)))+2*(2*b+(n-1+a))+4*m := by
    dsimp [w]
    omega
  apply hw'.trans
  rw [hnorm]
  simpa only [Nat.add_zero] using
    (((Nat.ModEq.refl (a+(a+2*(m-n)))).add hz₂).add hz4)

theorem both_high_labels {m n a : Nat} (hm : 0<m) (he : 2*n=m)
    (ht : (n-1+a)%2=0) :
    ∃ b₀ b₁ : Fin m, Seam m n a b₀.val ∧ Seam m n a b₁.val ∧
      b₁.val=b₀.val+n ∧
      ∀ u, u<4*m → u%(2*m)=balanceLabel m n a b₀.val%(2*m) →
        u=balanceLabel m n a b₀.val ∨ u=balanceLabel m n a b₁.val := by
  have he' : m%2=0 := by omega
  have hn : m/2=n := by omega
  obtain ⟨b₀,hb₀,hs⟩ := even_exact (n := n) (a := a) hm he' ht
  let b₁ : Fin m := ⟨b₀.val+n,by omega⟩
  have hb₁ : b₁.val=b₀.val+n := rfl
  refine ⟨b₀,b₁,(hs b₀).mpr (Or.inl rfl),(hs b₁).mpr (Or.inr (by omega)),hb₁,?_⟩
  let x := balanceLabel m n a b₀.val
  let y := balanceLabel m n a b₁.val
  have hx : x<4*m := Nat.mod_lt _ (by omega)
  have hy : y<4*m := Nat.mod_lt _ (by omega)
  have hturn : y=x+2*m ∨ x=y+2*m := by
    have ho := omitted_half_turn (a := a) (b := b₀.val) hm he
    rw [← hb₁] at ho
    rcases ho with ho | ho
    · have H := residue_half_turn (k := 2*m)
        (x := 2*omitted m n a b₀.val+2*m) (y := 2*omitted m n a b₁.val+2*m)
        (by omega) (by omega)
      simpa only [x,y,balanceLabel,show 2*(2*m)=4*m by omega] using H
    · have H := or_comm.mp (residue_half_turn (k := 2*m)
        (x := 2*omitted m n a b₁.val+2*m) (y := 2*omitted m n a b₀.val+2*m)
        (by omega) (by omega))
      simpa only [x,y,balanceLabel,show 2*(2*m)=4*m by omega] using H
  intro u hu heu
  change u%(2*m)=x%(2*m) at heu
  change u=x ∨ u=y
  have hm₂ : 0<2*m := by omega
  rcases hturn with ht | ht
  · have hl : x<2*m := by omega
    rw [Nat.mod_eq_of_lt hl, two_bounded_residues hm₂ (by omega : u<2*(2*m)) hl] at heu
    omega
  · have hl : y<2*m := by omega
    have hxu : x%(2*m)=y := (two_bounded_residues hm₂ (by omega : x<2*(2*m)) hl).mpr (Or.inr ht)
    rw [hxu,two_bounded_residues hm₂ (by omega : u<2*(2*m)) hl] at heu
    omega

#print axioms even_exact
#print axioms odd_exists
#print axioms omitted_half_turn
#print axioms omitted_low_label
#print axioms both_high_labels

end DensePrime.EvenSeamChoice
