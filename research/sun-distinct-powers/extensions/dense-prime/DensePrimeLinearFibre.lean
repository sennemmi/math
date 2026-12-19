import DensePrimeLinearGeometry

/-! Counting an affine slope trace in a square: slice first along the
dominant coordinate of a shortest vector. In each slice the determinant
span is only kL+L², rather than 2kL. This discrete bound needs no area
estimate or choice of reduced lattice basis. -/
namespace DensePrime.LinearLattice
open Finset

/-- Pigeonhole bound in the max norm, without a real square root. -/
theorem short_square {p : ℕ} [Fact p.Prime] (z : (ZMod p)ˣ) :
    (short z)^2 ≤ p := by
  let L := short z
  let f (q : P L) : ZMod p := (q.2.val:ZMod p)-(z:ZMod p)*(q.1.val:ZMod p)
  have hf : Function.Injective f := by
    intro a b he
    by_contra hne
    have hy : along z (delta a b) := by
      change ((↑a.2.val-↑b.2.val:ℤ):ZMod p)=(z:ZMod p)*((↑a.1.val-↑b.1.val:ℤ):ZMod p)
      push_cast
      dsimp [f] at he
      linear_combination he
    have low := minimal (fun h=>hne (delta_zero h)) hy
    exact (not_lt_of_ge low) (delta_height a b)
  have h := Fintype.card_le_of_injective f hf
  simpa [P,L,pow_two] using h

def axis {m : ℕ} (v : V) (q : P m) : ℕ :=
  if v.2.natAbs≤v.1.natAbs then q.1.val else q.2.val

private theorem det_bin_gap {m : ℕ} (v : V) (a b : P m)
    (hp : 0<height v)
    (h : axis v a/height v=axis v b/height v) :
    det v (coord a)-det v (coord b) ≤ ((height v*m+(height v)^2 : ℕ):ℤ) := by
  let L := height v
  have bound (i j : Fin m) : |(i.val:ℤ)-j.val|≤(m:ℤ) := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (coord_gap i j).le
  have vx : |v.1|≤(L:ℤ) := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (le_max_left v.1.natAbs v.2.natAbs)
  have vy : |v.2|≤(L:ℤ) := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (le_max_right v.1.natAbs v.2.natAbs)
  have sm : |((axis v a:ℕ):ℤ)-(axis v b:ℕ)|≤(L:ℤ) := by
    rw [←Int.natCast_natAbs]; exact_mod_cast (close_bucket hp h).le
  let A := v.1*((a.2.val:ℤ)-b.2.val)
  let B := v.2*((a.1.val:ℤ)-b.1.val)
  have eq : det v (coord a)-det v (coord b)=A-B := by dsimp [det,coord,A,B];ring
  have upper : A-B≤|A|+|B| := by
    have hA := le_abs_self A; have hB := le_abs_self (-B); rw [abs_neg] at hB; linarith
  rw [eq]; apply upper.trans
  change _ ≤ ((L*m+L^2:ℕ):ℤ)
  push_cast
  simp only [A,B,abs_mul]
  by_cases hc : v.2.natAbs≤v.1.natAbs
  · simp only [axis,if_pos hc] at sm
    have h₁ := mul_le_mul vx (bound a.2 b.2) (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul vy sm (abs_nonneg _) (by positivity)
    nlinarith only [h₁,h₂]
  · simp only [axis,if_neg hc] at sm
    have h₁ := mul_le_mul vx sm (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul vy (bound a.1 b.1) (abs_nonneg _) (by positivity)
    nlinarith only [h₁,h₂]

/-- A discrete, translation-invariant affine fibre estimate. -/
theorem fibre_bins {p m : ℕ} [Fact p.Prime] {z : (ZMod p)ˣ} {S : Finset (P m)}
    (hS : ∀ a∈S, ∀ b∈S, along z (delta a b)) :
    S.card ≤ ((m*short z+(short z)^2)/p+1)*(m/short z+1) := by
  classical
  obtain ⟨v,_,hl,hw⟩ := witness z
  let L := short z
  have hb : 0<L := positive z
  let D (q : P m) := det v (coord q)
  let bin (q : P m) := axis v q / L
  let T (j : ℕ) := (S.filter (fun q => bin q=j)).image D
  let base (j : ℕ) : ℤ := if h : (T j).Nonempty then (T j).min' h else 0
  have memT (q) (hq : q∈S) : D q∈T (bin q) :=
    mem_image_of_mem _ (mem_filter.mpr ⟨hq,rfl⟩)
  have hbase (q) (hq : q∈S) :
      ∃ q₀∈S, bin q₀=bin q ∧ D q₀=base (bin q) ∧ D q₀≤D q := by
    have hT : (T (bin q)).Nonempty := ⟨_,memT q hq⟩
    have hmin := min'_mem (T (bin q)) hT
    obtain ⟨q₀,hm,he⟩ := mem_image.mp hmin
    obtain ⟨hs,hb'⟩ := mem_filter.mp hm
    refine ⟨q₀,hs,hb',?_,?_⟩
    · simpa only [base,dif_pos hT] using he
    · rw [he]; exact min'_le _ _ (memT q hq)
  let key (q : P m) : ℕ := (D q - base (bin q)).toNat
  have liftKey (q) (hq : q∈S) : (key q:ℤ)=D q-base (bin q) := by
    obtain ⟨q₀,_,_,he,hle⟩ := hbase q hq
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (he ▸ hle))
  have bounded (q) (hq : q∈S) : key q≤m*L+L^2 := by
    obtain ⟨q₀,_,eh,eb,_⟩ := hbase q hq
    have hh : 0<height v := hw ▸ hb
    have hbin : axis v q/height v=axis v q₀/height v := by rw [hw]; exact eh.symm
    have hD := det_bin_gap v q q₀ hh hbin
    change D q - D q₀ ≤ _ at hD
    rw [eb,←liftKey q hq,hw,Nat.mul_comm (short z) m] at hD
    exact_mod_cast hD
  let f (q : P m) := (key q/p,bin q)
  let rect := range ((m*L+L^2)/p+1) ×ˢ range (m/L+1)
  have hcard : S.card≤rect.card := by
    apply card_le_card_of_injOn f
    · intro q hq
      have ha : axis v q≤m := by dsimp [axis];split <;> exact Nat.le_of_lt (Fin.isLt _)
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (bounded q hq))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ha))⟩
    · intro a ha b hb' he
      have h₁ : key a/p=key b/p := (Prod.mk.inj he).1
      have h₂ : bin a=bin b := (Prod.mk.inj he).2
      have e := det_same_mod hl (hS a ha b hb')
      change (D a:ZMod p)=(D b:ZMod p) at e
      have castKey (q) (hq : q∈S) : (key q:ZMod p)=(D q:ZMod p)-(base (bin q):ZMod p) := by
        simpa only [Int.cast_natCast,Int.cast_sub] using congrArg (fun t:ℤ=>(t:ZMod p)) (liftKey q hq)
      have ek : (key a:ZMod p)=(key b:ZMod p) := by rw [castKey a ha,castKey b hb',h₂,e]
      have keys := same_cast_bucket ek h₁
      have da := liftKey a ha
      rw [keys,h₂,liftKey b hb'] at da
      have de : D a=D b := by omega
      have hvpos : 0<height v := by rw [hw];exact hb
      have near := close_bucket hb h₂
      have small : height (delta a b)<L := by
        rw [parallel_gap v a b hvpos de]
        by_cases hc : v.2.natAbs≤v.1.natAbs <;> simpa [axis,hc] using near
      by_contra hne
      have low := minimal (fun h=>hne (delta_zero h)) (hS a ha b hb')
      exact (not_lt_of_ge low) small
  simpa [rect,L] using hcard

#print axioms short_square
#print axioms fibre_bins
end DensePrime.LinearLattice
