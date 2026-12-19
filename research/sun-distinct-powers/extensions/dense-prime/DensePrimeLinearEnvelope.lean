import DensePrimeLinearPrimitive
import DensePrimeLinearAggregate
import DensePrimeLinearBoardBound
import DensePrimeQuadraticInterval
/-! A linear modulus envelope for multiplicative rainbow matchings on a
translated interval of units. The prime case uses determinant bins,
the finite short-direction mass and the clique matching theorem.
Composite moduli already fall into the no-wrap quadratic regime. -/
namespace DensePrime.LinearEnvelope
open DensePrime.CliqueBoard DensePrime.QuadraticColumnCount DensePrime.QuadraticTrace
open DensePrime.LinearDirectionMass DensePrime.SquareSlope
open scoped BigOperators
private def heightOf (a b : ℤ) : Nat := max a.natAbs b.natAbs

private theorem height_cast (a b : ℤ) : ((heightOf a b:Nat):ℤ)=max |a| |b| := by
  unfold heightOf
  rcases le_total a.natAbs b.natAbs with h|h
  · have e : (a.natAbs:ℤ)≤(b.natAbs:ℤ) := by exact_mod_cast h
    rw [Int.natCast_natAbs,Int.natCast_natAbs] at e
    rw [max_eq_right h,max_eq_right e,Int.natCast_natAbs]
  · have e : (b.natAbs:ℤ)≤(a.natAbs:ℤ) := by exact_mod_cast h
    rw [Int.natCast_natAbs,Int.natCast_natAbs] at e
    rw [max_eq_left h,max_eq_left e,Int.natCast_natAbs]

private def signMagnitude (a b : ℤ) : Code :=
  if h : heightOf a b<113 then
    (⟨a.natAbs-1,by have H := le_max_left a.natAbs b.natAbs; dsimp [heightOf] at h; omega⟩,
      ⟨b.natAbs-1,by have H := le_max_right a.natAbs b.natAbs; dsimp [heightOf] at h; omega⟩,
      decide (b<0))
  else (0,0,false)

private theorem signMagnitude_1 {a b : ℤ} (h : heightOf a b<113) (ha : a≠0) :
    (signMagnitude a b).1.val+1=a.natAbs := by
  have H := Int.natAbs_pos.mpr ha
  simp only [signMagnitude,dif_pos h]
  omega

private theorem signMagnitude_2 {a b : ℤ} (h : heightOf a b<113) (hb : b≠0) :
    (signMagnitude a b).2.1.val+1=b.natAbs := by
  have H := Int.natAbs_pos.mpr hb
  simp only [signMagnitude,dif_pos h]
  omega

private theorem signMagnitude_injective {a b c e : ℤ} (ha : 0<a) (hc : 0<c)
    (hb : b≠0) (he : e≠0) (h₁ : heightOf a b<113) (h₂ : heightOf c e<113)
    (H : signMagnitude a b=signMagnitude c e) : a=c ∧ b=e := by
  have aa : a.natAbs=c.natAbs := (signMagnitude_1 h₁ ha.ne').symm.trans
    ((congrArg (fun t : Code => t.1.val+1) H).trans (signMagnitude_1 h₂ hc.ne'))
  have bb : b.natAbs=e.natAbs := (signMagnitude_2 h₁ hb).symm.trans
    ((congrArg (fun t : Code => t.2.1.val+1) H).trans (signMagnitude_2 h₂ he))
  have ac := congrArg (fun z : Nat => (z:ℤ)) aa
  have be := congrArg (fun z : Nat => (z:ℤ)) bb
  rw [Int.natCast_natAbs,Int.natCast_natAbs] at ac be
  rw [abs_of_pos ha,abs_of_pos hc] at ac
  have sign := congrArg (fun t : Code => t.2.2) H
  simp only [signMagnitude,dif_pos h₁,dif_pos h₂] at sign
  refine ⟨ac,?_⟩
  by_cases H : b<0
  · have he' : e<0 := by simpa [H] using sign.symm
    rw [abs_of_neg H,abs_of_neg he'] at be
    omega
  · have he' : ¬e<0 := by simpa [H] using sign.symm
    rwa [abs_of_nonneg (le_of_not_gt H),abs_of_nonneg (le_of_not_gt he')] at be


private theorem along_trace {k d : ℕ} (r : ZMod d) (x : Fin k → (ZMod d)ˣ)
    (t u : Fin k) :
    ∀ a∈tracePair (Board r x) t u, ∀ b∈tracePair (Board r x) t u,
      LinearLattice.along (Ratio x t u) (LinearLattice.delta a b) := by
  let z : ZMod d := Ratio x t u
  have hz : z*(x t:ZMod d)=(x u:ZMod d) :=
    congrArg (fun w : (ZMod d)ˣ => (w:ZMod d))
      (show Ratio x t u * x t=x u by change (x u*(x t)⁻¹)*x t=x u; simp [mul_assoc])
  have eq (v : Fin k × Fin k) (hv : v∈tracePair (Board r x) t u) :
      r+(v.2.val:ZMod d)=z*(r+(v.1.val:ZMod d)) := by
    apply (x t).isUnit.mul_right_cancel
    change Board r x v.2 t=(z*(r+(v.1.val:ZMod d)))*(x t:ZMod d)
    rw [mem_tracePair.mp hv]
    change (r+(v.1.val:ZMod d))*(x u:ZMod d)=(z*(r+(v.1.val:ZMod d)))*(x t:ZMod d)
    rw [←hz]
    ring
  intro a ha b hb
  change (((a.2.val:ℤ)-b.2.val:ℤ):ZMod d) = z*(((a.1.val:ℤ)-b.1.val:ℤ):ZMod d)
  push_cast
  linear_combination eq a ha - eq b hb

/-- The prime case, including wrap-around, for an arbitrary unit-valued shift. -/
theorem rainbow_prime {k p : ℕ} [Fact p.Prime] (hk : 16000≤k) (hd : 64*k<p)
    (r : ZMod p) (x : Fin k → (ZMod p)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit (r+(i.val:ZMod p))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => Board r x i (σ i)) := by
  classical
  let q := Board r x
  obtain ⟨hr,hc⟩ := normal (by omega : k≤p) hx hu
  apply LinearBoardBound.rainbow_of_linear_column_bound q (by simpa using hk) hr hc
  intro t
  let P := (Finset.univ : Finset (Fin k)).erase t
  let W := fun u : Fin k => (tracePair q t u).card
  have pn : P.card=k-1 := by simp [P]
  choose a b ha hb cop direction len using (fun u => LinearLattice.primitive_short (Ratio x t u))
  let M (u : Fin k) := heightOf (a u) (b u)
  let code (u : Fin k) := signMagnitude (a u) (b u)
  have mh (u) : M u=LinearLattice.short (Ratio x t u) := len u
  have mpos (u) : 0<M u := (Int.natAbs_pos.mpr (ha u).ne').trans_le (le_max_left _ _)
  have localBound (u : Fin k) (_ : u∈P) : (W u:ℚ)≤2+(k:ℚ)*(1/64+2/1011)+(k:ℚ)/(M u:ℚ) := by
    rw [mh]
    exact LinearLattice.rational_fibre hk hd (along_trace r x t u)
  have coded {u : Fin k} (H : u∈P.filter (fun u => M u<113)) :
      (code u).1.val+1=(a u).natAbs ∧ (code u).2.1.val+1=(b u).natAbs := by
    have H' := (Finset.mem_filter.mp H).2
    exact ⟨signMagnitude_1 H' (ha u).ne',signMagnitude_2 H' (hb u)⟩
  have hi : Set.InjOn code (P.filter (fun u => M u<113) : Finset (Fin k)) := by
    intro u hu v hv H
    obtain ⟨_,hus⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,hvs⟩ := Finset.mem_filter.mp hv
    obtain ⟨aa,bb⟩ := signMagnitude_injective (ha u) (ha v) (hb u) (hb v) hus hvs H
    have au : (a u).natAbs<p :=
      (le_max_left (a u).natAbs (b u).natAbs).trans_lt (hus.trans_le (by omega))
    have nz : ((a u:ℤ):ZMod p)≠0 := fun h => (ha u).ne' (LinearLattice.int_eq_zero_of_cast au h)
    have eV := direction v
    rw [←aa,←bb] at eV
    exact ratio_injective hx t (same_direction_same_slope (isUnit_iff_ne_zero.mpr nz) (direction u) eV)
  have hh (u : Fin k) (h : u∈P.filter (fun u => M u<113)) : height (code u)=M u := by
    unfold height M heightOf
    rw [(coded h).1,(coded h).2]
  have hp (u : Fin k) (h : u∈P.filter (fun u => M u<113)) : primitive (code u) := by
    unfold primitive
    rw [(coded h).1,(coded h).2]
    exact cop u
  have agg := LinearAggregate.trace_aggregate hk P pn (fun u => (W u:ℚ)) M (fun u _ => mpos u)
    localBound code hi hh hp
  have col := column_count q t hr
  have tgt : ((colLine q t).card:ℚ)≤(351/10000:ℚ)*((k*(k-1):ℕ):ℚ) := by
    rw [col,Nat.cast_sum]
    simpa only [Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,mul_assoc] using agg
  have crossQ : 10000*((colLine q t).card:ℚ) ≤ 351*((k*(k-1):ℕ):ℚ) := by linarith only [tgt]
  have crossN : 10000*(colLine q t).card ≤ 351*(k*(k-1)) := by exact_mod_cast crossQ
  have crossR : 10000*((colLine q t).card:ℝ) ≤ 351*((k*(k-1):ℕ):ℝ) := by exact_mod_cast crossN
  simpa only [Fintype.card_fin] using
    (show ((colLine q t).card:ℝ)≤(351/10000:ℝ)*((k*(k-1):ℕ):ℝ) by linarith only [crossR])

/-- All moduli: no primality, external matching assumption or bound involving k². -/
theorem rainbow {k d : ℕ} (hk : 16000≤k) (hd : 64*k<d)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r:ZMod d)+((i.val+1:ℕ):ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i =>
      ((r:ZMod d)+((i.val+1:ℕ):ZMod d))*(x (σ i):ZMod d)) := by
  by_cases hprime : d.Prime
  · letI : Fact d.Prime := ⟨hprime⟩
    have h (i : Fin k) : IsUnit (((r:ZMod d)+1)+(i.val:ZMod d)) := by
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod d)] using hu i
    obtain ⟨σ,hσ⟩ := rainbow_prime hk hd ((r:ZMod d)+1) x hx h
    exact ⟨σ,by simpa only [Board,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod d)] using hσ⟩
  · have hm := IntervalUnits.offset_width_lt_minFac (by omega : 1<d) (r:ZMod d) hu
    have hs := Nat.minFac_sq_le_self (by omega : 0<d) hprime
    have kk : k-1<d.minFac := by omega
    have hd' : (k-1)^2<d := (Nat.pow_lt_pow_left kk (by decide : 2≠0)).trans_le hs
    exact QuadraticInterval.rainbow (by omega) hd' r x hx hu

#print axioms rainbow_prime
#print axioms rainbow
end DensePrime.LinearEnvelope
