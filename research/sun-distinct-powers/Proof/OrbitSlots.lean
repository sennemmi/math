import OffsetAllocation
import Mathlib.Logic.Equiv.Fin.Basic

namespace SunDistinctPowers.CharZeroModule
open Function

/-- Place all size-two fibres at the front in consecutive two-slot blocks. -/
theorem pair_front_slots {n : ℕ} {K : Type*} [Fintype K] (key : Fin n → K) :
    ∃ (s : ℕ) (P : Fin s ≃ {c : K // Nat.card {i // key i=c}=2})
      (E : Equiv.Perm (Fin n)), 2*s ≤ n ∧
      ∀ (i : Fin n) (c : Fin s), key (E i) = (P c).val →
        i.val=2*c.val ∨ i.val=2*c.val+1 := by
  classical
  let Q := fun c : K => Nat.card {i // key i=c}=2
  let A := {i : Fin n // Q (key i)}
  let B := {i : Fin n // ¬ Q (key i)}
  let s := Fintype.card (Subtype Q)
  let t := Fintype.card B
  let P : Fin s ≃ Subtype Q := (Fintype.equivFin (Subtype Q)).symm
  let tail : Fin t ≃ B := (Fintype.equivFin B).symm
  have cardF (c : Subtype Q) : Fintype.card {i : Fin n // key i=c.val}=2 := by
    have hc : Nat.card {i : Fin n // key i=c.val}=2 := c.property
    simpa only [Nat.card_eq_fintype_card] using hc
  let eF (c : Subtype Q) : Fin 2 ≃ {i : Fin n // key i=c.val} :=
    (finCongr (cardF c).symm).trans (Fintype.equivFin _).symm
  let pairSigma : (Σ c : Fin s, Fin 2) ≃ (Σ c : Subtype Q, {i : Fin n // key i=c.val}) :=
    Equiv.sigmaCongr P (fun c => eF (P c))
  let pairA : Fin (s*2) ≃ A :=
    finProdFinEquiv.symm.trans (Equiv.sigmaEquivProd _ _).symm |>.trans
      (pairSigma.trans (Equiv.sigmaSubtypeFiberEquivSubtype key (fun _ => Iff.rfl)))
  let cat : Fin (s*2) ⊕ Fin t ≃ Fin n :=
    (Equiv.sumCongr pairA tail).trans (Equiv.sumCompl (fun i => Q (key i)))
  let jDef : Fin (s*2+t) ≃ Fin n := finSumFinEquiv.symm.trans cat
  have hN : s*2+t=n := by simpa using Fintype.card_congr jDef
  let E : Equiv.Perm (Fin n) := (finCongr hN.symm).trans jDef
  refine ⟨s,P,E,by omega,?_⟩
  intro i c h
  let j : Fin (s*2+t) := (finCongr hN.symm) i
  obtain ⟨l,hl⟩ := finSumFinEquiv.surjective j
  have hj : (finSumFinEquiv l).val = i.val := by rw [hl]; rfl
  have hcat : E i=cat l := by
    change cat (finSumFinEquiv.symm j)=cat l
    rw [← hl,Equiv.symm_apply_apply]
  rw [hcat] at h
  rcases l with l|r
  · let u : Fin s × Fin 2 := finProdFinEquiv.symm l
    have hKey : key (cat (.inl l)) = (P u.1).val := (eF (P u.1) u.2).property
    have hu : u.1=c := P.injective (Subtype.ext (hKey.symm.trans h))
    have hv : l.val=u.2.val+2*u.1.val :=
      congrArg Fin.val ((finProdFinEquiv : Fin s × Fin 2 ≃ Fin (s*2)).apply_symm_apply l).symm
    have hli : l.val=i.val := hj
    rw [hu] at hv
    have ht := u.2.isLt
    omega
  · have hx : ¬ Q (key (cat (.inr r))) := (tail r).property
    exact (hx (h ▸ (P c).property)).elim

#print axioms pair_front_slots
end SunDistinctPowers.CharZeroModule

namespace SunDistinctPowers.CharZeroModule

/-- Actually allocate a finite weight list to orbit fibres. The pair
prefix is certified by PairPrefix; the remaining slots inherit the
correct fibre cardinalities from the slot permutation. -/
theorem orbit_allocator {n : ℕ} {K : Type*} [Fintype K]
    (hm : 3 ≤ n) (a : Fin n → ℚ) (ha : Function.Injective a) (key : Fin n → K) (ban : K → ℚ) :
    ∃ wkey : Fin n → K, (∀ c, Nat.card {i // wkey i=c} = Nat.card {i // key i=c}) ∧
      ∀ c, Nat.card {i // key i=c}=2 → ∀ i j, wkey i=c → wkey j=c →
        i ≠ j → a i+a j ≠ ban c := by
  classical
  obtain ⟨s,P,E,hs,slot⟩ := pair_front_slots key
  let bans := List.ofFn (fun c : Fin s => ban (P c).val)
  let weights := List.ofFn a
  have hlen : 2*bans.length ≤ weights.length := by simpa [bans,weights] using hs
  have hW : (List.ofFn a).Nodup := List.nodup_ofFn.mpr ha
  by_cases hn : 3≤n
  · obtain ⟨w,hw,hcert⟩ := pair_prefix_allocation bans weights hW hlen (fun _ => by simpa [weights])
    have hlenW : w.length=n := by simpa [weights] using hw.length_eq
    let atPos (i : Fin n) := w.get (Fin.cast hlenW.symm i)
    have hp (i : Fin n) : ∃ j : Fin n, a j=atPos i := by
      have hi : atPos i ∈ w := List.get_mem w (Fin.cast hlenW.symm i)
      have hi' := hw.mem_iff.mp hi
      simpa [weights,eq_comm] using hi'
    choose f hf using hp
    have hfI : Function.Injective f := by
      intro i j he
      have he' := congrArg a he
      rw [hf,hf] at he'
      exact Fin.cast_injective _ ((hw.nodup_iff.mpr hW).injective_get he')
    let π : Equiv.Perm (Fin n) := Equiv.ofBijective f ⟨hfI,Finite.surjective_of_injective hfI⟩
    let pos := π.symm.trans E
    let wk := fun i => key (pos i)
    have hNatCard (c : K) : Nat.card {i // wk i=c} = Nat.card {i // key i=c} := by
      apply Nat.card_congr
      exact { toFun := fun i => ⟨pos i.val,i.property⟩
              invFun := fun i => ⟨pos.symm i.val,by simpa [wk] using i.property⟩
              left_inv := fun i => Subtype.ext (pos.symm_apply_apply i.val)
              right_inv := fun i => Subtype.ext (pos.apply_symm_apply i.val) }
    refine ⟨wk,hNatCard,?_⟩
    intro c hc i j hi hj hij
    obtain ⟨l,hl⟩ := P.surjective ⟨c,hc⟩
    have hl' : (P l).val=c := congrArg Subtype.val hl
    have hpi : (π.symm i).val=2*l.val ∨ (π.symm i).val=2*l.val+1 :=
      slot _ l (hi.trans hl'.symm)
    have hpj : (π.symm j).val=2*l.val ∨ (π.symm j).val=2*l.val+1 :=
      slot _ l (hj.trans hl'.symm)
    have hdifferent : (π.symm i).val ≠ (π.symm j).val :=
      fun he => hij (π.symm.injective (Fin.ext he))
    let l' : Fin bans.length := ⟨l.val,by simpa [bans] using l.isLt⟩
    have hok₀ : 2*l'.val < w.length := by dsimp [l']; omega
    have hok₁ : 2*l'.val+1 < w.length := by dsimp [l']; omega
    have hpair := pair_prefix_get hcert l' hok₀ hok₁
    have hb : bans[l'.val] = ban c := by simp [bans,l',hl']
    rw [hb] at hpair
    have haPos (v : Fin n) : a v = atPos (π.symm v) := by
      have hh := hf (π.symm v)
      change a (π (π.symm v)) = atPos (π.symm v) at hh
      simpa using hh
    have hpos0 (v : Fin n) (hv : (π.symm v).val=2*l.val) : atPos (π.symm v)=w[2*l'.val] := by
      exact congrArg w.get (Fin.ext hv)
    have hpos1 (v : Fin n) (hv : (π.symm v).val=2*l.val+1) : atPos (π.symm v)=w[2*l'.val+1] := by
      exact congrArg w.get (Fin.ext hv)
    rw [haPos i,haPos j]
    rcases hpi with hpi|hpi <;> rcases hpj with hpj|hpj
    · exact (hdifferent (hpi.trans hpj.symm)).elim
    · rw [hpos0 i hpi,hpos1 j hpj]; exact hpair
    · rw [hpos1 i hpi,hpos0 j hpj,add_comm]; exact hpair
    · exact (hdifferent (hpi.trans hpj.symm)).elim
  · exact False.elim (hn hm)

#print axioms orbit_allocator
end SunDistinctPowers.CharZeroModule

