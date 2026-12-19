import DensePrimeQuadraticColumnCount
import DensePrimeSquareSlope
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Nat.Prime.Basic

/-! The actual modulo-d multiplication board gives square traces. For a
nontrivial trace, arithmetic extracts a bona fide primitive direction:
no passage from modular ratios to rational ratios is assumed. -/
namespace DensePrime.QuadraticTrace

open DensePrime.QuadraticColumnCount DensePrime.QuadraticEnvelope DensePrime.SquareSlope

abbrev Board {k d : Nat} (r : ZMod d) (x : Fin k → (ZMod d)ˣ) :=
  fun i j : Fin k => (r+(i.val:ZMod d))*(x j:ZMod d)

private def pointEmb (k : Nat) : (Fin k × Fin k) ↪ Point where
  toFun v := ((v.1.val:ℤ),(v.2.val:ℤ))
  inj' := by
    intro u v e
    have he₁ : (u.1.val:ℤ)=(v.1.val:ℤ) := congrArg Prod.fst e
    have he₂ : (u.2.val:ℤ)=(v.2.val:ℤ) := congrArg Prod.snd e
    exact Prod.ext (Fin.ext (by exact_mod_cast he₁)) (Fin.ext (by exact_mod_cast he₂))

def trace {k d : Nat} (r : ZMod d) (x : Fin k → (ZMod d)ˣ) (t u : Fin k) :
    Finset Point := (tracePair (Board r x) t u).map (pointEmb k)

@[simp] theorem card_trace {k d : Nat} (r : ZMod d) (x : Fin k → (ZMod d)ˣ) (t u : Fin k) :
    (trace r x t u).card=(tracePair (Board r x) t u).card := Finset.card_map _

private theorem board_rows {k d : Nat} {r : ZMod d} {x : Fin k → (ZMod d)ˣ}
    (hx : Function.Injective x) (hu : ∀ i : Fin k, IsUnit (r+(i.val:ZMod d))) :
    ∀ i, Function.Injective (Board r x i) :=
  fun i _ _ h => hx (Units.ext ((hu i).mul_left_cancel h))

private theorem board_cols {k d : Nat} [NeZero d] {r : ZMod d} {x : Fin k → (ZMod d)ˣ}
    (hk : k≤d) : ∀ j, Function.Injective (fun i => Board r x i j) := by
  intro j i i' h
  have eq : (i.val:ZMod d)=(i'.val:ZMod d) := add_left_cancel ((x j).isUnit.mul_right_cancel h)
  have ev := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hk),ZMod.val_natCast_of_lt (i'.isLt.trans_le hk)] at ev
  exact Fin.ext ev

theorem normal {k d : Nat} [NeZero d] {r : ZMod d} {x : Fin k → (ZMod d)ˣ}
    (hk : k≤d) (hx : Function.Injective x) (hu : ∀ i : Fin k, IsUnit (r+(i.val:ZMod d))) :
    (∀ i, Function.Injective (Board r x i)) ∧
      (∀ j, Function.Injective (fun i => Board r x i j)) := ⟨board_rows hx hu,board_cols hk⟩

abbrev Ratio {k d : Nat} (x : Fin k → (ZMod d)ˣ) (t u : Fin k) : (ZMod d)ˣ :=
  x u * (x t)⁻¹

private theorem ratio_mul {k d : Nat} (x : Fin k → (ZMod d)ˣ) (t u : Fin k) :
    ((Ratio x t u : (ZMod d)ˣ):ZMod d)*(x t:ZMod d)=(x u:ZMod d) := by
  exact congrArg (fun w : (ZMod d)ˣ => (w:ZMod d)) (show Ratio x t u * x t=x u by
    change (x u*(x t)⁻¹)*x t=x u
    simp [mul_assoc])

theorem ratio_injective {k d : Nat} {x : Fin k → (ZMod d)ˣ}
    (hx : Function.Injective x) (t : Fin k) :
    Function.Injective (fun u => (Ratio x t u:ZMod d)) := by
  intro u v e
  apply hx
  apply Units.ext
  change (Ratio x t u:ZMod d)=(Ratio x t v:ZMod d) at e
  rw [←ratio_mul x t u,←ratio_mul x t v,e]

private theorem trace_box {k d : Nat} {r : ZMod d} {x : Fin k → (ZMod d)ˣ} {t u : Fin k}
    (p : Point) (hp : p∈trace r x t u) : box ((k:ℤ)-1) p := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hp
  have va := v.1.isLt
  have vb := v.2.isLt
  change 0≤(v.1.val:ℤ) ∧ (v.1.val:ℤ)≤(k:ℤ)-1 ∧ 0≤(v.2.val:ℤ) ∧ (v.2.val:ℤ)≤(k:ℤ)-1
  omega

private theorem trace_relation {k d : Nat} {r : ZMod d} {x : Fin k → (ZMod d)ˣ} {t u : Fin k}
    (p : Point) (hp : p∈trace r x t u) :
    (p.2:ZMod d)=(Ratio x t u:ZMod d)*(p.1:ZMod d)+((Ratio x t u:ZMod d)-1)*r := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hp
  have hh := mem_tracePair.mp hv
  let z : ZMod d := Ratio x t u
  have hpEq : r+(v.2.val:ZMod d)=z*(r+(v.1.val:ZMod d)) := by
    apply (x t).isUnit.mul_right_cancel
    change Board r x v.2 t=(z*(r+(v.1.val:ZMod d)))*(x t:ZMod d)
    rw [hh]
    change (r+(v.1.val:ZMod d))*(x u:ZMod d)=(z*(r+(v.1.val:ZMod d)))*(x t:ZMod d)
    rw [←ratio_mul x t u]
    ring
  change ((v.2.val:ℤ):ZMod d)=z*((v.1.val:ℤ):ZMod d)+(z-1)*r
  rw [Int.cast_natCast,Int.cast_natCast]
  linear_combination hpEq

private theorem trace_ne_both {k d : Nat} [NeZero d] {r : ZMod d}
    {x : Fin k → (ZMod d)ˣ} {t u : Fin k} (hk : k≤d)
    {p q : Point} (hp : p∈trace r x t u) (hq : q∈trace r x t u) (hne : p≠q) :
    p.1≠q.1 ∧ p.2≠q.2 := by
  obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hq
  have hv' := mem_tracePair.mp hv
  have hw' := mem_tracePair.mp hw
  have hc := board_cols (r:=r) (x:=x) hk
  constructor
  · intro e
    change (v.1.val:ℤ)=(w.1.val:ℤ) at e
    have e₁ : v.1=w.1 := Fin.ext (by exact_mod_cast e)
    have e₂ : v.2=w.2 := hc t (hv'.trans ((congrArg (fun i => Board r x i u) e₁).trans hw'.symm))
    exact hne (congrArg (pointEmb k) (Prod.ext e₁ e₂))
  · intro e
    change (v.2.val:ℤ)=(w.2.val:ℤ) at e
    have e₂ : v.2=w.2 := Fin.ext (by exact_mod_cast e)
    have e₁ : v.1=w.1 := hc u (hv'.symm.trans ((congrArg (fun i => Board r x i t) e₂).trans hw'))
    exact hne (congrArg (pointEmb k) (Prod.ext e₁ e₂))

theorem small_int_unit {k d : Nat} (hm : k<d.minFac) {a : ℤ}
    (ha : 0<a) (hL : a≤(k:ℤ)-1) : IsUnit (a:ZMod d) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime a d).mpr
  apply IsCoprime.symm
  apply Int.isCoprime_iff_nat_coprime.mpr
  rw [Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp hpa hpd
  have s : 0<a.natAbs := Int.natAbs_pos.mpr (ne_of_gt ha)
  have sn := Nat.le_of_dvd s hpa
  have hpk := hm.trans_le (Nat.minFac_le_of_dvd hp.two_le hpd)
  rw [←abs_of_nonneg ha.le,←Int.natCast_natAbs] at hL
  omega

/-- An affine square trace containing at least two points has an oriented
primitive direction that determines its slope and bounds its length. -/
theorem long_trace {k d : Nat} [NeZero d] (hk : 1≤k) (hkD : k≤d)
    (hd : (k-1)^2<d) (hm : k<d.minFac)
    (r : ZMod d) (x : Fin k → (ZMod d)ˣ) (t u : Fin k)
    (h₂ : 1<(trace r x t u).card) :
    ∃ a b : ℤ, 0<a ∧ b≠0 ∧ |a|≤(k:ℤ)-1 ∧ |b|≤(k:ℤ)-1 ∧
      a.natAbs.Coprime b.natAbs ∧ (b:ZMod d)=(Ratio x t u:ZMod d)*(a:ZMod d) ∧
      (((trace r x t u).card:ℤ)-1)*max |a| |b|≤(k:ℤ)-1 := by
  let P := trace r x t u
  have H2 : 1<P.card := h₂
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<P.card)
  have h₂' : 0<(P.erase p).card := by rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q,hq⟩ := Finset.card_pos.mp h₂'
  have hne : p≠q := (Finset.mem_erase.mp hq).1.symm
  have hq' : q∈P := (Finset.mem_erase.mp hq).2
  have hh := trace_ne_both hkD hp hq' hne
  obtain ⟨v,w,hv,hw,hit,hjt⟩ : ∃ v w : Point, v∈P ∧ w∈P ∧ v.1<w.1 ∧ v.2≠w.2 := by
    rcases lt_or_gt_of_ne hh.1 with H | H
    · exact ⟨p,q,hp,hq',H,hh.2⟩
    · exact ⟨q,p,hq',hp,H,hh.2.symm⟩
  have hSize : ((k:ℤ)-1)*((k:ℤ)-1)<(d:ℤ) := by
    have h : (((k-1)^2:Nat):ℤ)<(d:ℤ) := by exact_mod_cast hd
    rwa [Nat.cast_pow,Nat.cast_sub hk,Nat.cast_one,pow_two] at h
  obtain ⟨a,b,ap,bn,asa,asb,bez,mod,load⟩ := trace_direction (by omega) hSize hv hw hit hjt
    trace_box (Ratio x t u) (((Ratio x t u:ZMod d)-1)*r) trace_relation
    (fun a ha hL => small_int_unit hm ha hL)
  exact ⟨a,b,ap,bn,asa,asb,Int.isCoprime_iff_nat_coprime.mp bez,mod,load⟩

#print axioms normal
#print axioms ratio_injective
#print axioms long_trace

end DensePrime.QuadraticTrace
