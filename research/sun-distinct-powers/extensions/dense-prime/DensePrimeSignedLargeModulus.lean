import DensePrimeSignedNormalizedAll
import DensePrimeFewCollisions
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Prime.Basic

/-! Two collisions normalize an arbitrary integer shift. If no pair
of columns has two different collisions, the exact finite union bound
already wins. Thus the signed real proof is fed only by bona fide unit
rows with deterministic signed bounds. -/
namespace DensePrime.SignedLargeModulus

open DensePrime.SignedLift

private def idx {k : Nat} (i : Fin k) : ℤ := (i.val:ℤ)+1

private theorem index_inj {k : Nat} : Function.Injective (@idx k) := by
  intro a b h
  apply Fin.ext
  dsimp [idx] at h
  omega

private theorem idx_bounds {k : Nat} (i : Fin k) : 1 ≤ idx i ∧ idx i ≤ k := by
  have hi := i.isLt
  unfold idx
  constructor <;> omega

private theorem idx_diff {k : Nat} (i j : Fin k) : (idx i-idx j).natAbs<k := by
  have a := idx_bounds i
  have b := idx_bounds j
  have h : |idx i-idx j|<(k:ℤ) := by rw [abs_lt]; omega
  rw [←Int.natCast_natAbs] at h
  exact_mod_cast h

private theorem index_mod_inj {k d : Nat} [NeZero d] (h : k<d) :
    Function.Injective (fun i : Fin k => (idx i:ZMod d)) := by
  intro i j e
  have hi := i.isLt
  have hj := j.isLt
  change ((idx i:ℤ):ZMod d)=((idx j:ℤ):ZMod d) at e
  simp only [idx,Int.cast_add,Int.cast_natCast,Int.cast_one] at e
  have ec : (i.val:ZMod d)=(j.val:ZMod d) := add_right_cancel e
  have ev := congrArg ZMod.val ec
  rw [ZMod.val_natCast_of_lt (hi.trans h),ZMod.val_natCast_of_lt (hj.trans h)] at ev
  exact Fin.ext ev

private theorem unit_of_all_projections {d : Nat} {z : ℤ}
    (he : ∀ p, p.Prime → p∣d → (z:ZMod p)≠0) : IsUnit (z:ZMod d) := by
  apply (ZMod.coe_int_isUnit_iff_isCoprime z d).mpr
  apply IsCoprime.symm
  apply Int.isCoprime_iff_nat_coprime.mpr
  rw [Int.natAbs_natCast]
  apply Nat.coprime_of_dvd
  intro p hp hz hd
  exact he p hp hd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hz))

theorem from_two_collisions {k d : Nat} (hk : 3≤k) (hd : 2*(k-1)^(2*k)<d) (hm : k<d.minFac)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r:ZMod d)+(idx i:ZMod d)))
    {i j s t u v : Fin k} (huv : u≠v) (his : i≠s)
    (H : ((r:ZMod d)+idx i)*(x u:ZMod d)=((r:ZMod d)+idx j)*(x v:ZMod d))
    (H' : ((r:ZMod d)+idx s)*(x u:ZMod d)=((r:ZMod d)+idx t)*(x v:ZMod d)) :
    ∃ σ : Equiv.Perm (Fin k),
      Function.Injective (fun i => ((r:ZMod d)+idx i)*(x (σ i):ZMod d)) := by
  have hdP : 0<d := by omega
  have hkD : k<d := hm.trans_le (Nat.minFac_le hdP)
  letI : NeZero d := ⟨by omega⟩
  letI : Fact (1<d) := ⟨by omega⟩
  have hij : i≠j := by
    intro e
    subst j
    apply huv
    apply hx
    exact Units.ext ((hu i).mul_left_cancel H)
  have htj : t≠j := by
    intro e
    subst t
    apply his
    have e := (x u).isUnit.mul_right_cancel (H.trans H'.symm)
    exact index_mod_inj hkD (add_left_cancel e)
  let L := multiplier (idx i) (idx j) (idx s) (idx t)
  have he := collision_shift (r:ZMod d) (idx i:ZMod d) (idx j:ZMod d)
    (idx s:ZMod d) (idx t:ZMod d) (x u) (x v:ZMod d) H H'
  have heL : (L:ZMod d)*(r:ZMod d) =
    (((idx t-idx j)*idx i-(idx s-idx i)*idx j:ℤ):ZMod d) := by
    simpa only [L,multiplier,Int.cast_sub,Int.cast_mul] using he
  have hL : IsUnit (L:ZMod d) := by
    apply unit_of_all_projections
    intro p hp hdP
    letI : Fact p.Prime := ⟨hp⟩
    have kp := hm.trans_le (Nat.minFac_le_of_dvd hp.two_le hdP)
    exact multiplier_mod_prime_ne_zero hdP r (idx i) (idx j) (idx s) (idx t)
      (fun he => hij (index_inj he)) (fun he => htj (index_inj he))
      ((idx_diff i j).trans kp) ((idx_diff t j).trans kp) heL
  have hLN : L≠0 := by
    intro e
    apply hL.ne_zero
    simp [e]
  let M := (k-1)^2
  let a (w : Fin k) := label (idx i) (idx j) (idx s) (idx t) (idx w)
  have hmod (w : Fin k) :
      (a w:ZMod d)=(L:ZMod d)*((r:ZMod d)+idx w) :=
    normalized_label_mod r (idx i) (idx j) (idx s) (idx t) (x u) (x v:ZMod d) H H' (idx w)
  have ua (w : Fin k) : IsUnit (a w:ZMod d) := by rw [hmod]; exact hL.mul (hu w)
  have na (w : Fin k) : a w≠0 := by intro z; apply (ua w).ne_zero; simp [z]
  have ai : Function.Injective a := by
    intro f g eq
    apply index_inj
    have e : L*(idx f-idx g)=0 := by
      change label (idx i) (idx j) (idx s) (idx t) (idx f)=
        label (idx i) (idx j) (idx s) (idx t) (idx g) at eq
      unfold label at eq
      change multiplier (idx i) (idx j) (idx s) (idx t)*(idx f-idx g)=0
      linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hLN)
  have ha (w : Fin k) : |a w|≤(M:ℤ) := by
    have B := label_bound (k:=(k:ℤ)) (by omega)
      (idx_bounds i).1 (idx_bounds i).2 (idx_bounds j).1 (idx_bounds j).2
      (idx_bounds s).1 (idx_bounds s).2 (idx_bounds t).1 (idx_bounds t).2
      (idx_bounds w).1 (idx_bounds w).2
    simpa only [a,M,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1≤k),Nat.cast_one,pow_two] using B
  have hM : 1≤M := by
    dsimp only [M]
    rw [pow_two]
    have h : 1≤k-1 := by omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul h h
  have hd' : 2*M^k<d := by
    change 2*((k-1)^2)^k<d
    rwa [←pow_mul]
  obtain ⟨σ,hσ⟩ := DensePrime.SignedNormalizedAll.normalized_rainbow hk hM hd' ha ua na ai hx
  refine ⟨σ,?_⟩
  intro f g heq
  apply hσ
  change (a f:ZMod d)*(x (σ f):ZMod d)=(a g:ZMod d)*(x (σ g):ZMod d)
  change ((r:ZMod d)+idx f)*(x (σ f):ZMod d)=((r:ZMod d)+idx g)*(x (σ g):ZMod d) at heq
  rw [hmod f,hmod g,mul_assoc,mul_assoc,heq]

/-- The original arithmetic progression, at any signed or nonnegative
shift, with distinct unit columns and every row a unit. -/
theorem rainbow {k d : Nat} (hk : 3≤k) (hd : 2*(k-1)^(2*k)<d) (hm : k<d.minFac)
    (r : ℤ) (x : Fin k → (ZMod d)ˣ) (hx : Function.Injective x)
    (hu : ∀ i : Fin k, IsUnit ((r:ZMod d)+(idx i:ZMod d))) :
    ∃ σ : Equiv.Perm (Fin k),
      Function.Injective (fun i => ((r:ZMod d)+idx i)*(x (σ i):ZMod d)) := by
  classical
  let q : Fin k → Fin k → ZMod d := fun i j => ((r:ZMod d)+idx i)*(x j:ZMod d)
  by_cases sparse : ∀ u v i j s t : Fin k, u≠v → q i u=q j v → q s u=q t v → i=s ∧ j=t
  · exact DensePrime.FewCollisions.rainbow (q:=q) sparse
  · push_neg at sparse
    obtain ⟨u,v,i,j,s,t,huv,H,H',hf⟩ := sparse
    have his : i≠s := by
      intro e
      apply hf e
      subst s
      have D := (x v).isUnit.mul_right_cancel (H.symm.trans H')
      have hδ : k<d := hm.trans_le (Nat.minFac_le (by omega))
      letI : NeZero d := ⟨by omega⟩
      exact index_mod_inj hδ (add_left_cancel D)
    exact from_two_collisions hk hd hm r x hx hu huv his H H'

#print axioms from_two_collisions
#print axioms rainbow

end DensePrime.SignedLargeModulus
