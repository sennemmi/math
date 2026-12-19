import DensePrimeQuadraticBoardBound
import DensePrimeQuadraticAggregate
import DensePrimeQuadraticTrace

/-! Quadratic envelope assembled for actual modular unit boards; there
is no assumed line bound or probabilistic input in the final theorem. -/
namespace DensePrime.QuadraticAll

open DensePrime.CliqueBoard DensePrime.QuadraticColumnCount DensePrime.QuadraticTrace
open DensePrime.QuadraticAggregate DensePrime.DirectionMass DensePrime.SquareSlope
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
  if h : heightOf a b<58 then
    (⟨a.natAbs-1,by have H := le_max_left a.natAbs b.natAbs; dsimp [heightOf] at h; omega⟩,
      ⟨b.natAbs-1,by have H := le_max_right a.natAbs b.natAbs; dsimp [heightOf] at h; omega⟩,
      decide (b<0))
  else (0,0,false)

private theorem signMagnitude_1 {a b : ℤ} (h : heightOf a b<58) (ha : a≠0) :
    (signMagnitude a b).1.val+1=a.natAbs := by
  have H := Int.natAbs_pos.mpr ha
  simp only [signMagnitude,dif_pos h]
  omega

private theorem signMagnitude_2 {a b : ℤ} (h : heightOf a b<58) (hb : b≠0) :
    (signMagnitude a b).2.1.val+1=b.natAbs := by
  have H := Int.natAbs_pos.mpr hb
  simp only [signMagnitude,dif_pos h]
  omega

private theorem signMagnitude_injective {a b c e : ℤ} (ha : 0<a) (hc : 0<c)
    (hb : b≠0) (he : e≠0) (h₁ : heightOf a b<58) (h₂ : heightOf c e<58)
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

/-- Actual quadratic-width theorem for all moduli, with only genuine
unit assumptions on the progression and the distinct columns. -/
theorem rainbow {k d : Nat} (hk : 4096≤k) (hd : (k-1)^2<d) (hm : k<d.minFac)
    (r : ZMod d) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit (r+(i.val:ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => Board r x i (σ i)) := by
  classical
  have dp : 0<d := by omega
  letI : NeZero d := ⟨dp.ne'⟩
  have kd : k≤d := (hm.trans_le (Nat.minFac_le dp)).le
  let q := Board r x
  obtain ⟨hr,hc⟩ := normal kd hx hu
  apply DensePrime.QuadraticBoardBound.rainbow_of_quadratic_column_bound q (by simpa using hk) hr hc
  intro t
  let P := (Finset.univ : Finset (Fin k)).erase t
  let W := fun u : Fin k => (trace r x t u).card
  let B := P.filter (fun u => 1<W u)
  have bp : B⊆P := Finset.filter_subset _ _
  have pn : P.card≤k := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_le_card (Finset.subset_univ P)
  have dirs (u : Fin k) : ∃ a b : ℤ, 0<a ∧ b≠0 ∧ (u∈B →
      |a|≤(k:ℤ)-1 ∧ |b|≤(k:ℤ)-1 ∧ a.natAbs.Coprime b.natAbs ∧
      (b:ZMod d)=(Ratio x t u:ZMod d)*(a:ZMod d) ∧ ((W u:ℤ)-1)*max |a| |b|≤(k:ℤ)-1) := by
    by_cases H : u∈B
    · obtain ⟨a,b,ap,bn,aa,ab,g,z,l⟩ := long_trace (by omega) kd hd hm r x t u
        ((Finset.mem_filter.mp H).2)
      exact ⟨a,b,ap,bn,fun _ => ⟨aa,ab,g,z,l⟩⟩
    · exact ⟨1,1,by decide,by decide,fun h => (H h).elim⟩
  choose a b ha hb spec using dirs
  let M (u : Fin k) := heightOf (a u) (b u)
  let code (u : Fin k) := signMagnitude (a u) (b u)
  have mpos (u : Fin k) : 0<M u := (Int.natAbs_pos.mpr (ha u).ne').trans_le (le_max_left _ _)
  have localLoad (u : Fin k) (h : u∈B) : (W u:ℚ)≤1+((k:ℚ)-1)/(M u:ℚ) := by
    have L := (spec u h).2.2.2.2
    rw [←height_cast] at L
    have Lq : ((W u:ℚ)-1)*(M u:ℚ)≤(k:ℚ)-1 := by exact_mod_cast L
    have pos : (0:ℚ)<M u := by exact_mod_cast mpos u
    have T := (le_div_iff₀ pos).mpr Lq
    linarith only [T]
  have outside (u : Fin k) (hp : u∈P) (hn : u∉B) : (W u:ℚ)≤1 := by
    have lw : W u≤1 := le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩))
    exact_mod_cast lw
  have coded {u : Fin k} (H : u∈B.filter (fun u => M u<58)) :
      (code u).1.val+1=(a u).natAbs ∧ (code u).2.1.val+1=(b u).natAbs := by
    have H' := (Finset.mem_filter.mp H).2
    exact ⟨signMagnitude_1 H' (ha u).ne',signMagnitude_2 H' (hb u)⟩
  have hi : Set.InjOn code (B.filter (fun u => M u<58) : Finset (Fin k)) := by
    intro u hu v hv H
    obtain ⟨hub,hus⟩ := Finset.mem_filter.mp hu
    obtain ⟨hvb,hvs⟩ := Finset.mem_filter.mp hv
    obtain ⟨aa,bb⟩ := signMagnitude_injective (ha u) (ha v) (hb u) (hb v) hus hvs H
    obtain ⟨hA,_,_,eU,_⟩ := spec u hub
    obtain ⟨_,_,_,eV,_⟩ := spec v hvb
    rw [←aa,←bb] at eV
    exact ratio_injective hx t
      (same_direction_same_slope (small_int_unit hm (ha u) ((le_abs_self _).trans hA)) eU eV)
  have hh (u : Fin k) (h : u∈B.filter (fun u => M u<58)) : height (code u)=M u := by
    unfold height M heightOf
    rw [(coded h).1,(coded h).2]
  have hp (u : Fin k) (h : u∈B.filter (fun u => M u<58)) : primitive (code u) := by
    unfold primitive
    rw [(coded h).1,(coded h).2]
    exact (spec u (Finset.mem_filter.mp h).1).2.2.1
  have agg := trace_aggregate hk P B bp pn (fun u => (W u:ℚ)) M (fun u _ => mpos u)
    localLoad outside code hi hh hp
  have col := column_count q t hr
  simp_rw [show ∀ u, (tracePair q t u).card=W u by intro u; exact (card_trace r x t u).symm] at col
  have agg' : ((colLine q t).card:ℚ)≤(344/10000:ℚ)*(k:ℚ)*((k:ℚ)-1) := by
    rw [col,Nat.cast_sum]
    exact agg
  have tgt : ((colLine q t).card:ℚ)≤(344/10000:ℚ)*((k*(k-1):Nat):ℚ) := by
    push_cast [Nat.cast_sub (by omega : 1≤k)]
    linarith only [agg']
  have crossQ : 10000*((colLine q t).card:ℚ) ≤ 344*((k*(k-1):Nat):ℚ) := by
    linarith only [tgt]
  have crossN : 10000*(colLine q t).card ≤ 344*(k*(k-1)) := by exact_mod_cast crossQ
  have crossR : 10000*((colLine q t).card:ℝ) ≤ 344*((k*(k-1):Nat):ℝ) := by exact_mod_cast crossN
  simpa only [Fintype.card_fin] using (show ((colLine q t).card:ℝ)≤
      (344/10000:ℝ)*((k*(k-1):Nat):ℝ) by linarith only [crossR])

/-- The board of consecutive elements r+1,…,r+k, in usual offset notation. -/
theorem interval {k d : Nat} (hk : 4096≤k) (hd : (k-1)^2<d) (hm : k<d.minFac)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r:ZMod d)+((i.val+1:Nat):ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i =>
      ((r:ZMod d)+((i.val+1:Nat):ZMod d))*(x (σ i):ZMod d)) := by
  have h (i : Fin k) : IsUnit (((r:ZMod d)+1)+(i.val:ZMod d)) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod d)] using hu i
  obtain ⟨σ,hσ⟩ := rainbow hk hd hm ((r:ZMod d)+1) x hx h
  refine ⟨σ,?_⟩
  simpa only [Board,Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod d)] using hσ

#print axioms rainbow
#print axioms interval

end DensePrime.QuadraticAll
