import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Lean.Elab.Tactic.Omega

/-! Exact parameter bounds for the same-mod-four positive even gap branch. -/
namespace DensePrime.EvenModFourParameters

def alpha (d c : Nat) := min d c
def big (d c : Nat) := max d c
def S (h d c : Nat) := (h-alpha d c-big d c)/4
def N (d c : Nat) := (alpha d c+big d c)/4
def A (d c : Nat) := alpha d c/2

def Exceptional (h d c : Nat) : Prop :=
  (h=20 ∧ alpha d c=2 ∧ big d c=10) ∨
  (h=36 ∧ alpha d c=4 ∧ big d c=16)

private theorem exact_values {h d c : Nat}
    (hh : h%4=0) (hd : d%2=0) (hc : c%2=0) (hmod : d%4=c%4)
    (hb : alpha d c+big d c≤h) :
    4*S h d c = h-alpha d c-big d c ∧
    4*N d c = alpha d c+big d c ∧ 2*A d c=alpha d c := by
  unfold S N A alpha big at *
  rcases le_total d c with h | h
  · simp only [Nat.min_eq_left h,Nat.max_eq_right h] at *
    omega
  · simp only [Nat.min_eq_right h,Nat.max_eq_left h] at *
    omega

theorem base_bounds {h d c : Nat} (hh : h%4=0)
    (hd : 0<d) (hc : 0<c) (hdiv : 8*d≤h) (hcL : 2*c≤h)
    (hd₂ : d%2=0) (hc₂ : c%2=0) (hmod : d%4=c%4) (hne : d≠c) :
    0<S h d c ∧ 0<N d c ∧ A d c<N d c ∧ A d c<S h d c ∧ N d c-S h d c≤A d c := by
  have hα : alpha d c≤d := Nat.min_le_left _ _
  have hB : 2*big d c≤h := by
    unfold big
    rcases le_total d c with h | h
    · rwa [Nat.max_eq_right h]
    · rw [Nat.max_eq_left h]; omega
  have hαB : alpha d c<big d c := by
    unfold alpha big
    rcases le_total d c with h | h
    · rw [Nat.min_eq_left h,Nat.max_eq_right h]; omega
    · rw [Nat.min_eq_right h,Nat.max_eq_left h]; omega
  obtain ⟨hs,hn,ha⟩ := exact_values hh hd₂ hc₂ hmod (by omega : alpha d c+big d c≤h)
  omega

theorem large_bounds {h d c : Nat} (hh : h%4=0) (hlarge : 96≤h)
    (hdiv : 8*d≤h) (hcL : 2*c≤h) (hd₂ : d%2=0) (hc₂ : c%2=0)
    (hmod : d%4=c%4) : A d c+3≤S h d c := by
  have hα : alpha d c≤d := Nat.min_le_left _ _
  have hB : 2*big d c≤h := by
    unfold big
    rcases le_total d c with h | h
    · rwa [Nat.max_eq_right h]
    · rw [Nat.max_eq_left h]; omega
  obtain ⟨hs,hn,ha⟩ := exact_values hh hd₂ hc₂ hmod (by omega : alpha d c+big d c≤h)
  omega

/-! The only finite case, split into an exact two-coordinate selector and
11 independent one-coordinate certificates. This avoids a single nested
kernel reduction of 24*12*48 examples. -/
def SmallPair (l d : Nat) : Prop :=
  (l=5 ∧ d=2) ∨
  (l=9 ∧ d=2) ∨
  (l=9 ∧ d=4) ∨
  (l=11 ∧ d=2) ∨
  (l=11 ∧ d=4) ∨
  (l=12 ∧ d=2) ∨
  (l=12 ∧ d=4) ∨
  (l=14 ∧ d=2) ∨
  (l=14 ∧ d=4) ∨
  (l=17 ∧ d=2) ∨
  (l=17 ∧ d=4)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem pair_certificate : ∀ (l : Fin 24) (d : Fin 12),
    5≤l.val → Nat.Prime (2*(4*l.val)+1) →
    0<d.val → d.val%2=0 → d.val∣4*l.val → 8*d.val≤4*l.val →
    (4*l.val=48 → d.val≠6) → SmallPair l.val d.val := by
  unfold SmallPair
  decide

private def ValidCol (l d : Nat) (c : Fin 48) : Prop :=
    0<c.val → c.val%2=0 → 2*c.val≤4*l → d%4=c.val%4 → d≠c.val →
    (N d c.val<S (4*l) d c.val ∨ A d c.val+3≤S (4*l) d c.val) ∨
      Exceptional (4*l) d c.val

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem column_certificate {l d : Nat} (hd : SmallPair l d) :
    ∀ c : Fin 48, ValidCol l d c := by
  unfold SmallPair at hd
  rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals unfold ValidCol Exceptional
  all_goals decide

private theorem small_certificate : ∀ (l : Fin 24) (d : Fin 12) (c : Fin 48),
    5≤l.val → Nat.Prime (2*(4*l.val)+1) →
    0<d.val → d.val%2=0 → d.val∣4*l.val → 8*d.val≤4*l.val →
    0<c.val → c.val%2=0 → 2*c.val≤4*l.val → d.val%4=c.val%4 →
    d.val≠c.val → (4*l.val=48 → d.val≠6) →
    (N d.val c.val<S (4*l.val) d.val c.val ∨ A d.val c.val+3≤S (4*l.val) d.val c.val) ∨
      Exceptional (4*l.val) d.val c.val := by
  intro l d c h5 hp hd hd2 hdvd hd8 hc hc2 hcL residue ne no6
  exact column_certificate (pair_certificate l d h5 hp hd hd2 hdvd hd8 no6) c hc hc2 hcL residue ne

theorem ladder_or_exception {h d c : Nat} (hp : Nat.Prime (2*h+1))
    (hh : h%4=0) (hmin : 20≤h)
    (hd : 0<d) (hd₂ : d%2=0) (hdvd : d∣h) (hdL : 8*d≤h)
    (hc : 0<c) (hc₂ : c%2=0) (hcL : 2*c≤h)
    (hmod : d%4=c%4) (hne : d≠c) (hex : h=48 → d≠6) :
    (N d c<S h d c ∨ A d c+3≤S h d c) ∨ Exceptional h d c := by
  by_cases hl : 96≤h
  · exact Or.inl (Or.inr (large_bounds hh hl hdL hcL hd₂ hc₂ hmod))
  · let l : Fin 24 := ⟨h/4,by omega⟩
    let di : Fin 12 := ⟨d,by omega⟩
    let ci : Fin 48 := ⟨c,by omega⟩
    have hL : 4*l.val=h := by dsimp [l]; omega
    have h5 : 5≤l.val := by dsimp [l]; omega
    have C := small_certificate l di ci h5
    rw [hL] at C
    exact C hp hd hd₂ hdvd hdL hc hc₂ hcL hmod hne hex

theorem exceptional_lt {h d c : Nat} (he : Exceptional h d c) :
    A d c<S h d c := by
  rcases he with ⟨hh,ha,hb⟩|⟨hh,ha,hb⟩
  · rw [A,S,hh,ha,hb]; decide
  · rw [A,S,hh,ha,hb]; decide

#print axioms exceptional_lt
#print axioms base_bounds
#print axioms large_bounds
#print axioms ladder_or_exception

end DensePrime.EvenModFourParameters
