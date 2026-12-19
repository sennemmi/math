import DensePrimeGainCycles
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact signed gain arithmetic. Modular coordinates are used only to
establish product congruences; the strict size bound lifts them to exact
integer equalities before any rational cancellation. -/
namespace DensePrime.SignedGainArithmetic

open DensePrime.GainPaths

variable {k d M : Nat}

def Adj (a : Fin k → ℤ) (x : Fin k → (ZMod d)ˣ) (u v : Fin k) : Prop :=
  ∃ i j : Fin k, (a i : ZMod d)*(x u : ZMod d)=(a j : ZMod d)*(x v : ZMod d)

theorem adj_symm {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} (e : Adj a x u v) : Adj a x v u := by
  obtain ⟨i,j,H⟩ := e
  exact ⟨j,i,H.symm⟩

noncomputable def first {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} (e : Adj a x u v) : Fin k := Classical.choose e

noncomputable def second {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} (e : Adj a x u v) : Fin k := Classical.choose (Classical.choose_spec e)

theorem chosen_collision {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} (e : Adj a x u v) :
    (a (first e) : ZMod d)*(x u : ZMod d)=(a (second e) : ZMod d)*(x v : ZMod d) :=
  Classical.choose_spec (Classical.choose_spec e)

private theorem cancel_unit {n : Nat} (u : (ZMod n)ˣ) {b c : ZMod n}
    (h : b*(u:ZMod n)=c*(u:ZMod n)) : b=c := by
  have h' := congrArg (fun x : ZMod n => x*(↑u⁻¹:ZMod n)) h
  have hinv : (u:ZMod n)*(↑u⁻¹:ZMod n)=1 := by simp
  simpa only [mul_assoc,hinv,mul_one] using h'

private theorem exact_of_cast {n : Nat} {b c B : ℤ} (hb : |b|≤B) (hc : |c|≤B)
    (hn : 2*B<(n:ℤ)) (H : (b:ZMod n)=(c:ZMod n)) : b=c := by
  have H' : ((b-c:ℤ):ZMod n)=0 := by rw [Int.cast_sub,H,sub_self]
  by_contra hne
  have hd := Int.natAbs_le_of_dvd_ne_zero
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp H') (sub_ne_zero.mpr hne)
  rw [Int.natAbs_natCast] at hd
  have hd' : (n:ℤ) ≤ ((b-c).natAbs:ℤ) := by exact_mod_cast hd
  have ht : |b-c|≤|b|+|c| := abs_sub _ _
  rw [Int.natCast_natAbs] at hd'
  linarith

private theorem pow_mono (M u v : Nat) (hM : 1≤M) (huv : u≤v) :
    (M:ℤ)^u≤(M:ℤ)^v := by
  have hM' : (1:ℤ)≤(M:ℤ) := by exact_mod_cast hM
  have he : v=u+(v-u) := by omega
  have hpow (j : Nat) : (1:ℤ)≤(M:ℤ)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have hz : (0:ℤ)≤(M:ℤ)^j := le_trans (by decide : (0:ℤ)≤1) ih
      simpa only [one_mul] using mul_le_mul ih hM' (by decide : (0:ℤ)≤1) hz
  calc
    (M:ℤ)^u = (M:ℤ)^u*1 := by simp
    _ ≤ (M:ℤ)^u * (M:ℤ)^(v-u) :=
      mul_le_mul_of_nonneg_left (hpow (v-u)) (pow_nonneg (by exact_mod_cast (Nat.zero_le M)) _)
    _ = (M:ℤ)^v := by rw [← pow_add,← he]

private theorem abs_mul_bound {b c B C : ℤ} (hb : |b|≤B) (hc : |c|≤C) :
    |b*c|≤B*C := by
  rw [abs_mul]
  exact mul_le_mul hb hc (abs_nonneg _) ((abs_nonneg _).trans hb)

noncomputable def numerator {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} : Walk (Adj a x) u v → ℤ
  | .nil _ => 1
  | .snoc w e => numerator w * a (first e)

noncomputable def denominator {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} : Walk (Adj a x) u v → ℤ
  | .nil _ => 1
  | .snoc w e => denominator w * a (second e)

/-- Along any walk, cross multiplication telescopes in the residue ring.
No cancellation of a possibly zero row residue is used. -/
theorem walk_congruence {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    {u v : Fin k} (w : Walk (Adj a x) u v) :
    (numerator w : ZMod d)*(x u : ZMod d)=
      (denominator w : ZMod d)*(x v : ZMod d) := by
  induction w with
  | nil => simp [numerator,denominator]
  | @snoc v q w e ih =>
    simp only [numerator,denominator,Int.cast_mul]
    calc
      _ = (a (first e):ZMod d)*((numerator w:ZMod d)*(x u:ZMod d)) := by ring
      _ = (denominator w:ZMod d)*((a (first e):ZMod d)*(x v:ZMod d)) := by rw [ih]; ring
      _ = (denominator w:ZMod d)*((a (second e):ZMod d)*(x q:ZMod d)) := by rw [chosen_collision e]
      _ = _ := by ring

theorem walk_bound {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (ha : ∀ i, |a i|≤(M:ℤ)) {u v : Fin k} (w : Walk (Adj a x) u v) :
    |numerator w|≤(M:ℤ)^(GainCycles.length w) ∧
      |denominator w|≤(M:ℤ)^(GainCycles.length w) := by
  induction w with
  | nil => simp [numerator,denominator,GainCycles.length]
  | snoc w e ih =>
    simp only [numerator,denominator,GainCycles.length,pow_succ]
    exact ⟨abs_mul_bound ih.1 (ha _),abs_mul_bound ih.2 (ha _)⟩

theorem short_closed_integer {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ))
    {u : Fin k} (w : Walk (Adj a x) u u) (hw : GainCycles.length w≤k) :
    numerator w=denominator w := by
  have hb := walk_bound ha w
  have hp := pow_mono M _ _ hM hw
  have hd' : 2*(M:ℤ)^k<(d:ℤ) := by exact_mod_cast hd
  exact exact_of_cast (hb.1.trans hp) (hb.2.trans hp) hd'
    (cancel_unit (x u) (walk_congruence w))

/-- Two collision witnesses on the same directed edge have exactly equal
integer cross products, under the same size bound as the walk theorem. -/
theorem witness_cross {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hk : 2≤k) (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ))
    {u v i j i' j' : Fin k}
    (H : (a i:ZMod d)*(x u:ZMod d)=(a j:ZMod d)*(x v:ZMod d))
    (H' : (a i':ZMod d)*(x u:ZMod d)=(a j':ZMod d)*(x v:ZMod d)) :
    a i*a j'=a i'*a j := by
  have hp := pow_mono M 2 k hM hk
  have hd' : 2*(M:ℤ)^k<(d:ℤ) := by exact_mod_cast hd
  have hb (e f : Fin k) : |a e*a f|≤(M:ℤ)^k :=
    (show |a e*a f|≤(M:ℤ)^2 by rw [pow_two]; exact abs_mul_bound (ha e) (ha f)).trans hp
  apply exact_of_cast (hb i j') (hb i' j) hd'
  simp only [Int.cast_mul]
  apply cancel_unit (x u)
  calc
    _ = (a j':ZMod d)*((a i:ZMod d)*(x u:ZMod d)) := by ring
    _ = (a j:ZMod d)*((a j':ZMod d)*(x v:ZMod d)) := by rw [H]; ring
    _ = (a j:ZMod d)*((a i':ZMod d)*(x u:ZMod d)) := by rw [H']
    _ = _ := by ring

theorem witness_ratio {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hk : 2≤k) (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ))
    (hn : ∀ i, a i≠0)
    {u v i j i' j' : Fin k}
    (H : (a i:ZMod d)*(x u:ZMod d)=(a j:ZMod d)*(x v:ZMod d))
    (H' : (a i':ZMod d)*(x u:ZMod d)=(a j':ZMod d)*(x v:ZMod d)) :
    (a i:ℚ)/(a j:ℚ)=(a i':ℚ)/(a j':ℚ) := by
  have hj : (a j:ℚ)≠0 := by exact_mod_cast hn j
  have hj' : (a j':ℚ)≠0 := by exact_mod_cast hn j'
  apply (div_eq_div_iff hj hj').mpr
  exact_mod_cast witness_cross hk hM hd ha H H'

noncomputable def edgeGain {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hn : ∀ i, a i≠0) {u v : Fin k} (e : Adj a x u v) : ℚˣ :=
  Units.mk0 ((a (first e):ℚ)/(a (second e):ℚ)) (div_ne_zero
    (by exact_mod_cast hn (first e)) (by exact_mod_cast hn (second e)))

private theorem denominator_ne {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hn : ∀ i, a i≠0) {u v : Fin k} (w : Walk (Adj a x) u v) : denominator w≠0 := by
  induction w with
  | nil => simp [denominator]
  | snoc w e ih => exact mul_ne_zero ih (hn _)

theorem walk_gain_ratio {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hn : ∀ i, a i≠0) {u v : Fin k} (w : Walk (Adj a x) u v) :
    ((gain (edgeGain hn) w : ℚˣ):ℚ)=(numerator w:ℚ)/(denominator w:ℚ) := by
  induction w with
  | nil => simp [gain,numerator,denominator]
  | snoc w e ih =>
    simp only [gain,Units.val_mul,ih,numerator,denominator,Int.cast_mul,edgeGain,
      Units.val_mk0,div_mul_div_comm]

theorem short_closed_gain {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ)) (hn : ∀ i, a i≠0)
    {u : Fin k} (w : Walk (Adj a x) u u) (hw : GainCycles.length w≤k) :
    gain (edgeGain hn) w=1 := by
  apply Units.ext
  have H := short_closed_integer hM hd ha w hw
  have hne : (denominator w:ℚ)≠0 := by exact_mod_cast denominator_ne hn w
  simp only [walk_gain_ratio hn w,H,div_self hne,Units.val_one]

theorem reversed_gain {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hk : 2≤k) (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ)) (hn : ∀ i, a i≠0)
    {u v : Fin k} (e : Adj a x u v) :
    edgeGain hn (adj_symm e)=(edgeGain hn e)⁻¹ := by
  have H := witness_ratio hk hM hd ha hn
    (chosen_collision (adj_symm e)) (chosen_collision e).symm
  apply Units.ext
  simpa [edgeGain,inv_div] using H

/-- Rational potentials reflecting every collision in the signed model. -/
theorem exists_signed_potentials {a : Fin k → ℤ} {x : Fin k → (ZMod d)ˣ}
    (hk : 2≤k) (hM : 1≤M) (hd : 2*M^k<d) (ha : ∀ i, |a i|≤(M:ℤ)) (hn : ∀ i, a i≠0) :
    ∃ P : Fin k → ℚˣ, ∀ {u v} (e : Adj a x u v), P v=P u*edgeGain hn e := by
  apply GainCycles.exists_potential_of_short_checks adj_symm (edgeGain hn)
    (fun e => reversed_gain hk hM hd ha hn e)
  intro u w hw
  exact short_closed_gain hM hd ha hn w (by simpa using hw)

#print axioms walk_congruence
#print axioms short_closed_integer
#print axioms witness_ratio
#print axioms short_closed_gain
#print axioms exists_signed_potentials

end DensePrime.SignedGainArithmetic
