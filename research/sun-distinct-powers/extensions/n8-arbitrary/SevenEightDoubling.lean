import SevenEightChainOrbit
import EightFiniteCoverage

namespace SunDistinctPowers.EightLocal.SevenEightDoubling
open SimpleGraph SevenEightChains

def two {d : ℕ} (hmin : 9 < d.minFac) : (ZMod d)ˣ :=
  ZMod.unitOfCoprime 2 (Nat.coprime_of_lt_minFac (by decide) (by omega)).symm

theorem coe_two {d : ℕ} (hmin : 9 < d.minFac) : (two hmin : ZMod d) = 2 :=
  ZMod.coe_unitOfCoprime _ _

theorem not_prime {d : ℕ} (hmin : 9 < d.minFac)
    (h : ¬ PositivePrimePower d) : ¬ d.Prime := by
  intro hp
  have hd : 9 < d := hmin.trans_le (Nat.minFac_le hp.pos)
  exact h ⟨d,0,hp,hd,by simp⟩

theorem mod_gt64 {d : ℕ} (hd : 1 < d) (hmin : 9 < d.minFac)
    (h : ¬ PositivePrimePower d) : 64 < d := by
  have hs := Nat.minFac_sq_le_self (by omega : 0 < d) (not_prime hmin h)
  have h100 : 10*10 ≤ d.minFac*d.minFac := Nat.mul_le_mul (by omega) (by omega)
  rw [pow_two] at hs
  omega

theorem no_short_two_pow {d : ℕ} (hd : 64 < d) (hmin : 9 < d.minFac)
    (hcomp : ¬ d.Prime) (T : (ZMod d)ˣ) (hT : (T : ZMod d)=2)
    (s : ℕ) (hs : 0 < s) (h8 : s ≤ 8) : T^s ≠ 1 := by
  intro h
  have hc : ((2^s : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
    simpa [units_pow_cast,hT,Nat.cast_pow] using congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) h
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc
  have hpos : 1 ≤ 2^s := by
    have hh : 0 < (2:ℕ)^s := by positivity
    omega
  have hv := (Nat.modEq_iff_dvd' hpos).mp hm.symm
  interval_cases s
  all_goals simp only [show 2^1-1=1 by decide,show 2^2-1=3 by decide,
    show 2^3-1=7 by decide,show 2^4-1=15 by decide,show 2^5-1=31 by decide,
    show 2^6-1=63 by decide,show 2^7-1=127 by decide,show 2^8-1=255 by decide] at hv
  all_goals first
    | (have := Nat.le_of_dvd (by decide : 0<1) hv; omega)
    | (have := Nat.le_of_dvd (by decide : 0<3) hv; omega)
    | (have := Nat.le_of_dvd (by decide : 0<7) hv; omega)
    | (have := Nat.le_of_dvd (by decide : 0<15) hv; omega)
    | (have := Nat.le_of_dvd (by decide : 0<31) hv; omega)
    | (have := Nat.le_of_dvd (by decide : 0<63) hv; omega)
    | (have he := (Nat.dvd_prime_two_le (by decide : Nat.Prime 127) (by omega : 2≤d)).mp hv
       subst d
       exact hcomp (by decide))
    | (have he : Nat.Coprime d 15 :=
         Nat.coprime_of_lt_minFac (by decide : (3 : ℕ) ≠ 0) (by omega : 3<d.minFac) |>.mul_right
           (Nat.coprime_of_lt_minFac (by decide : (5 : ℕ) ≠ 0) (by omega : 5<d.minFac))
       have hp : d ∣ 17*15 := hv
       have h17 : d∣17 := he.dvd_of_dvd_mul_right hp
       have := Nat.le_of_dvd (by decide : (0:ℕ)<17) h17
       omega)

private theorem two_heads {d : ℕ} (T : (ZMod d)ˣ) (x : Fin 8 → (ZMod d)ˣ)
    (hx : Function.Injective x) [DecidableRel (doublingGraph T x).Adj]
    (hD : 6 ≤ (doublingGraph T x).edgeFinset.card) :
    ((Finset.univ.image x).filter fun z => T⁻¹*z ∉ Finset.univ.image x).card ≤ 2 := by
  classical
  let H := {j : Fin 8 // ∃ i, x j = T*x i}
  let G := doublingGraph T x
  let f (e : G.Dart) : H × Bool :=
    if h : x e.toProd.2 = T*x e.toProd.1 then (⟨e.toProd.2,⟨_,h⟩⟩,true)
    else (⟨e.toProd.1,⟨_,e.adj.2.resolve_left h⟩⟩,false)
  have hi : Function.Injective f := by
    intro a b h
    unfold f at h
    split at h <;> split at h
    next ha hb =>
      have hh : a.toProd.2=b.toProd.2 := congrArg (fun p : H×Bool => p.1.val) h
      apply Dart.toProd_injective
      exact Prod.ext (hx (mul_left_cancel (ha.symm.trans ((congrArg x hh).trans hb)))) hh
    next => have hh := congrArg Prod.snd h; contradiction
    next => have hh := congrArg Prod.snd h; contradiction
    next ha hb =>
      have aa := a.adj.2.resolve_left ha
      have bb := b.adj.2.resolve_left hb
      have hh : a.toProd.1=b.toProd.1 := congrArg (fun p : H×Bool => p.1.val) h
      apply Dart.toProd_injective
      exact Prod.ext hh (hx (mul_left_cancel (aa.symm.trans ((congrArg x hh).trans bb))))
  have hcnt := Fintype.card_le_of_injective f hi
  rw [G.dart_card_eq_twice_card_edges,Fintype.card_prod,Fintype.card_bool] at hcnt
  change 6 ≤ G.edgeFinset.card at hD
  let R := Finset.univ.filter (fun j : Fin 8 => ¬ ∃ i : Fin 8, x j=T*x i)
  have hR : R.card = 8-Fintype.card H := by
    calc
      R.card = Fintype.card {j : Fin 8 // ¬ ∃ i : Fin 8, x j=T*x i} :=
        (Fintype.card_of_subtype R (by intro i; simp [R])).symm
      _ = Fintype.card (Fin 8)-Fintype.card H :=
        Fintype.card_subtype_compl (fun j : Fin 8 => ∃ i : Fin 8, x j=T*x i)
      _ = 8-Fintype.card H := by simp only [Fintype.card_fin]
  have hEq : (Finset.univ.image x).filter (fun z => T⁻¹*z ∉ Finset.univ.image x) = R.image x := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,hn⟩ := Finset.mem_filter.mp hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨by simp,?_⟩,rfl⟩
      rintro ⟨i,he⟩
      exact hn (Finset.mem_image.mpr ⟨i,by simp,by rw [he,← mul_assoc,inv_mul_cancel,one_mul]⟩)
    · rintro hz
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j,by simp,rfl⟩,?_⟩
      intro hh
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hh
      exact (Finset.mem_filter.mp hj).2 ⟨i,by rw [hi,← mul_assoc,mul_inv_cancel,one_mul]⟩
  rw [hEq,Finset.card_image_of_injective _ hx,hR]
  omega

theorem matching_of_six_doublings {d : ℕ} (hd : 64 < d) (hmin : 9 < d.minFac)
    (hcomp : ¬ d.Prime) (T : (ZMod d)ˣ) (hT : (T : ZMod d)=2)
    (x : Fin 8 → (ZMod d)ˣ) (hx : Function.Injective x)
    [DecidableRel (doublingGraph T x).Adj]
    (hD : 6 ≤ (doublingGraph T x).edgeFinset.card) :
    ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => residueCell x i (σ i)) := by
  classical
  let S := Finset.univ.image x
  have hSc : S.card = 8 := by simp [S,Finset.card_image_of_injective _ hx]
  obtain ⟨a,z,t,f,ha,hf⟩ := one_or_two_layout S T hSc (no_short_two_pow hd hmin hcomp T hT)
    (two_heads T x hx hD)
  obtain ⟨σ,hσ⟩ := one_or_two_chain_match hd hmin T hT z t ha
  have hmem (i : Fin 8) : ∃ j, x j=layout T a z t i := by
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (f i).property
    exact ⟨j,hj.trans (hf i)⟩
  choose g hg using hmem
  have hgi : Function.Injective g := by
    intro i j hh
    apply f.injective
    exact Subtype.ext ((hf i).trans ((hg i).symm.trans ((congrArg x hh).trans ((hg j).trans (hf j).symm))))
  let e := Equiv.ofBijective g (Fintype.bijective_iff_injective_and_card _ |>.mpr ⟨hgi,rfl⟩)
  refine ⟨σ.trans e,?_⟩
  intro i j h
  apply hσ
  change residueCell x i (g (σ i)) = residueCell x j (g (σ j)) at h
  simpa [residueCell,hg] using h

theorem doubled_bad_le {d : ℕ} (hd : 64 < d) (hmin : 9 < d.minFac)
    (hpp : ¬ PositivePrimePower d) (T : (ZMod d)ˣ) (hT : (T : ZMod d)=2)
    (x : Fin 8 → (ZMod d)ˣ) (hx : Function.Injective x)
    [DecidableRel (doublingGraph T x).Adj]
    (hn : ¬ ∃ σ : Equiv.Perm (Fin 8), Function.Injective (fun i => residueCell x i (σ i))) :
    (doublingGraph T x).edgeFinset.card ≤ 5 := by
  by_contra! he
  exact hn (matching_of_six_doublings hd hmin (not_prime hmin hpp) T hT x hx (by omega))

#print axioms matching_of_six_doublings
#print axioms doubled_bad_le
end SunDistinctPowers.EightLocal.SevenEightDoubling
