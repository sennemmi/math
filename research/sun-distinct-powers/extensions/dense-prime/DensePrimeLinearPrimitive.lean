import DensePrimeLinearFibre
import DensePrimeQuadraticTrace

namespace DensePrime.LinearLattice

private theorem gcd_represent {x y : ℤ} (hx : 0<x) (hy : y≠0) :
    ∃ (g : Nat) (a b u v : ℤ), 0<g ∧ x=(g:ℤ)*a ∧ y=(g:ℤ)*b ∧
      0<a ∧ b≠0 ∧ u*a+v*b=1 ∧ (g:ℤ)≤x ∧ |a|≤|x| ∧ |b|≤|y| := by
  let g := x.gcd y
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt hx))
  have hgZ : 0<(g:ℤ) := by exact_mod_cast hg
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  change x=(g:ℤ)*a at ha
  change y=(g:ℤ)*b at hb
  have ha₀ : 0<a := by
    by_contra! H
    have h := mul_nonpos_of_nonneg_of_nonpos hgZ.le H
    linarith only [ha,hx,h]
  have hb₀ : b≠0 := by intro H; apply hy; rw [hb,H,mul_zero]
  let u := x.gcdA y
  let v := x.gcdB y
  have HG : (g:ℤ)=(g:ℤ)*(u*a+v*b) := by
    calc
      (g:ℤ) = x*u+y*v := Int.gcd_eq_gcd_ab x y
      _ = (g:ℤ)*(u*a+v*b) := by rw [ha,hb]; ring
  have UB : u*a+v*b=1 := by
    apply mul_left_cancel₀ (ne_of_gt hgZ)
    simpa only [mul_one] using HG.symm
  have hg1 : (1:ℤ)≤g := by omega
  have ha1 : (1:ℤ)≤a := by omega
  have hx' : (g:ℤ)≤x := by
    rw [ha]
    exact le_mul_of_one_le_right hgZ.le ha1
  have hAA : |a|≤|x| := by
    rw [ha,abs_mul,abs_of_nonneg hgZ.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg a)
  have hBB : |b|≤|y| := by
    rw [hb,abs_mul,abs_of_nonneg hgZ.le]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hg1 (abs_nonneg b)
  exact ⟨g,a,b,u,v,hg,ha,hb,ha₀,hb₀,UB,hx',hAA,hBB⟩


/-- Orient and primitively reduce a shortest congruence direction. The
common divisor is strictly below the prime, so cancellation is legitimate. -/
theorem primitive_short {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) :
    ∃ a b : ℤ, 0<a ∧ b≠0 ∧ a.natAbs.Coprime b.natAbs ∧
      (b:ZMod p)=(z:ZMod p)*(a:ZMod p) ∧ height (a,b)=short z := by
  have po := (Fact.out : p.Prime).two_le
  have pos := positive z
  have sqb := short_square z
  have Lsmall : short z<p := by
    by_contra! h
    have hs := Nat.pow_le_pow_left h 2
    nlinarith only [hs,sqb,po]
  obtain ⟨v,hn,hl,hw⟩ := witness z
  have aS : v.1.natAbs < p := (le_max_left _ _).trans_lt (hw.trans_lt Lsmall)
  have bS : v.2.natAbs < p := (le_max_right _ _).trans_lt (hw.trans_lt Lsmall)
  have m : (v.2:ZMod p)=(z:ZMod p)*(v.1:ZMod p) := hl
  have an : v.1≠0 := by
    intro e
    rw [e,Int.cast_zero,mul_zero] at m
    exact hn (Prod.ext e (int_eq_zero_of_cast bS m))
  have bn : v.2≠0 := by
    intro e
    rw [e,Int.cast_zero] at m
    have h : (v.1:ZMod p)=0 := z.isUnit.mul_left_cancel (m.symm.trans (mul_zero _).symm)
    exact hn (Prod.ext (int_eq_zero_of_cast aS h) e)
  obtain ⟨x,y,hx,hy,hm,H⟩ : ∃ x y : ℤ, 0<x ∧ y≠0 ∧
      (y:ZMod p)=(z:ZMod p)*(x:ZMod p) ∧ height (x,y)=short z := by
    rcases lt_or_gt_of_ne an with neg|plus
    · refine ⟨-v.1,-v.2,by omega,neg_ne_zero.mpr bn,?_,?_⟩
      · rw [Int.cast_neg,Int.cast_neg,m,mul_neg]
      · simpa [height] using hw
    · exact ⟨v.1,v.2,plus,bn,m,hw⟩
  obtain ⟨g,a,b,u,w,hg,ha,hb,ap,bn,bez,hgx,hax,hby⟩ := gcd_represent hx hy
  have gx : g≤x.natAbs := by
    have hz : (x.natAbs:ℤ)=x := by rw [Int.natCast_natAbs,abs_of_pos hx]
    exact_mod_cast (hgx.trans_eq hz.symm)
  have gp : g<p := by
    apply gx.trans_lt
    exact (le_max_left _ _).trans_lt (H.trans_lt Lsmall)
  have gunit : IsUnit (g:ZMod p) := isUnit_iff_ne_zero.mpr (by
    intro hzero
    have vv := congrArg ZMod.val hzero
    rw [ZMod.val_natCast_of_lt gp,ZMod.val_zero] at vv
    omega)
  have am : (b:ZMod p)=(z:ZMod p)*(a:ZMod p) := by
    rw [ha,hb,Int.cast_mul,Int.cast_mul,Int.cast_natCast] at hm
    apply gunit.mul_left_cancel
    exact hm.trans (by ring)
  have sm₁ : a.natAbs≤x.natAbs := by
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hax;exact_mod_cast hax
  have sm₂ : b.natAbs≤y.natAbs := by
    rw [←Int.natCast_natAbs,←Int.natCast_natAbs] at hby;exact_mod_cast hby
  have sh : height (a,b)≤short z := (max_le_max sm₁ sm₂).trans_eq H
  have ns : (a,b)≠(0:V) := by intro e; have h := congrArg Prod.fst e; change a=0 at h;omega
  exact ⟨a,b,ap,bn,Int.isCoprime_iff_nat_coprime.mp ⟨u,w,bez⟩,am,
    le_antisymm sh (minimal ns am)⟩

/-- Uniform numerical form of the discrete bin bound for long intervals. -/
theorem rational_fibre {p k : ℕ} [Fact p.Prime] {z : (ZMod p)ˣ} {S : Finset (P k)}
    (hk : 16000≤k) (hd : 64*k<p)
    (hS : ∀ a∈S, ∀ b∈S, along z (delta a b)) :
    (S.card:ℚ)≤2+(k:ℚ)*(1/64+2/1011)+(k:ℚ)/(short z:ℚ) := by
  let L := short z
  let K : ℚ := k
  let Q : ℚ := p
  let B : ℚ := L
  have ln : 0<L := positive z
  have pn := (Fact.out : p.Prime).pos
  have k0 : 0≤K := by dsimp [K];positivity
  have q0 : 0<Q := by dsimp [Q];exact_mod_cast pn
  have b0 : 0<B := by dsimp [B];exact_mod_cast ln
  have bb : L^2≤p := short_square z
  have lg : 1011*L≤p := by
    by_cases e : L≤1011
    · exact (Nat.mul_le_mul_left 1011 e).trans (by omega)
    · exact (Nat.mul_le_mul_right L (Nat.le_of_not_ge e)).trans (by simpa [sq] using bb)
  have line : B/Q ≤ 1/1011 := by
    apply (div_le_iff₀ q0).mpr
    have h : (1011:ℚ)*B≤Q := by dsimp [B,Q];exact_mod_cast lg
    linarith only [h]
  have side : K/Q ≤ 1/64 := by
    apply (div_le_iff₀ q0).mpr
    have h : (64:ℚ)*K<Q := by dsimp [K,Q];exact_mod_cast hd
    linarith only [h]
  have bq : B^2/Q ≤ 1 := by
    apply (div_le_iff₀ q0).mpr
    have h : B^2≤Q := by dsimp [B,Q];exact_mod_cast bb
    linarith only [h]
  have divUp (a b : ℕ) (hb : 0<b) : ((a/b:ℕ):ℚ)≤(a:ℚ)/(b:ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast hb : (0:ℚ)<b)).mpr
    exact_mod_cast Nat.div_mul_le_self a b
  have left : ((((k*L+L^2)/p:ℕ):ℚ)+1)≤(K*B+B^2)/Q+1 := by
    apply add_le_add_left
    have en : ((k*L+L^2:ℕ):ℚ)=K*B+B^2 := by dsimp [K,B];push_cast;rfl
    exact (divUp (k*L+L^2) p pn).trans_eq (congrArg (fun t:ℚ => t/(p:ℚ)) en)
  have right : (((k/L:ℕ):ℚ)+1) ≤ K/B+1 := add_le_add_left (divUp k L ln) _
  calc
    (S.card:ℚ) ≤ ((((k*L+L^2)/p:ℕ):ℚ)+1)*(((k/L:ℕ):ℚ)+1) := by
      exact_mod_cast (fibre_bins hS)
    _ ≤ ((K*B+B^2)/Q+1)*(K/B+1) := mul_le_mul left right (by positivity) (by positivity)
    _ = 1+K/B+K*(K/Q)+2*K*(B/Q)+B^2/Q := by field_simp [q0.ne',b0.ne'];ring
    _ ≤ _ := by
      change _ ≤ 2+K*(1/64+2/1011)+K/B
      linarith only [mul_le_mul_of_nonneg_left side k0,
        mul_le_mul_of_nonneg_left line (by positivity : 0≤2*K), bq]

#print axioms primitive_short
#print axioms rational_fibre
end DensePrime.LinearLattice
