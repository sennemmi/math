import DistinctPowersEightRestricted
import EightFiniteCoverage

namespace SunDistinctPowers.EightLocal
open scoped BigOperators
open Function
open SunPower.ScaledValuation

private theorem prime_bulk {m d : ℕ} (hm : 6 ≤ m) (hm8 : m ≤ 8)
    (h : PositivePrimePower d) : ConsecutiveUnitMatching d m := by
  obtain ⟨p,k,hp,hp9,rfl⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  intro x hx
  interval_cases m
  · exact six_prime_power_local (p:=p) (k:=k) hp9
      (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
  · exact seven_prime_power_local (p:=p) (k:=k) hp9
      (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)
  · exact eight_prime_power (p:=p) (k:=k) hp9
      (fun i => (x i : ZMod (p^(k+1)))) (Units.val_injective.comp hx)


private theorem classKey_pow {G : Type*} [Group G] (h : ∀ g : G,
    ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9)) (g : G) {n : ℕ} (hn : 0 < n) (hn8 : n ≤ 8) :
    classKey (g^n) = classKey g := by
  by_cases hz : orderOf g = 0
  · simp [classKey,orderOf_pow' g hn.ne',hz]
  · have hfin : IsOfFinOrder g := by by_contra hf; exact hz (orderOf_eq_zero_iff.mpr hf)
    have hpow : IsOfFinOrder (g^n) := hfin.pow
    simp only [classKey, hz, hpow.orderOf_pos.ne', if_false]
    exact congrArg some (preserve_zpowers (n:=8) h hn (by omega) g hfin)

/-- The only remaining prime-power restriction is on finite generator classes of size 6, 7 or 8. -/
theorem distinct_powers_eight_mixed_small_classes {G : Type*} [Group G]
    (h : ∀ g : G, ¬ (2 ≤ orderOf g ∧ orderOf g ≤ 9)) (a : Fin 8 → G) (ha : Injective a)
    (hrestrict : ∀ i : Fin 8, orderOf (a i) ≠ 0 →
      let m := Nat.card {j : Fin 8 // classKey (a j) = classKey (a i)}
      6 ≤ m → PositivePrimePower (orderOf (a i))) :
    ∃ σ : Equiv.Perm (Fin 8), Injective (fun i => a (σ i)^(i.val+1)) := by
  classical
  let key (i : Fin 8) := classKey (a i)
  let K := Set.range key
  letI : Fintype K := Fintype.ofFinite _
  let key' (i : Fin 8) : K := ⟨key i,⟨i,rfl⟩⟩
  let F (k : K) := { i : Fin 8 // key' i = k }
  let width (k : K) := Fintype.card (F k)
  let e (k : K) : Fin (width k) ≃ F k := (Fintype.equivFin _).symm
  let label : (Σ k, Fin (width k)) ≃ Fin 8 :=
    (Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv key')
  have hkey (k : K) (i : Fin (width k)) : key' (label ⟨k,i⟩) = k := (e k i).property
  have hwpos (k : K) : 0 < width k := by
    obtain ⟨j,hj⟩ := k.property
    exact Fintype.card_pos_iff.mpr ⟨⟨j, Subtype.ext hj⟩⟩
  have htot : ∑ k, width k = 8 := by
    simpa only [Fintype.card_sigma,Fintype.card_fin,width] using Fintype.card_congr label
  have hw8 (k : K) : width k ≤ 8 := by
    rw [← htot]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  obtain ⟨slot,htab⟩ := slots_of_checked_layout width hwpos htot
  apply assemble_on_assigned_slots width label slot a
  · intro k
    let y (i : Fin (width k)) := a (label ⟨k,i⟩)
    let w (i : Fin (width k)) := (slot ⟨k,i⟩).val+1
    have hy : Injective y :=
      fun i j hij => Fin.ext (congrArg (fun t : Σ k, Fin (width k) => t.2.val) (label.injective (ha hij)))
    have hwb (i : Fin (width k)) : w i ≤ 8 := by
      have := (slot ⟨k,i⟩).isLt
      unfold w
      omega
    have hwp (i : Fin (width k)) : 0 < w i := Nat.succ_pos _
    have hcls (i : Fin (width k)) : classKey (y i) = k.val :=
      congrArg Subtype.val (hkey k i)
    rcases hK : k.val with _|S
    · have hzero (i : Fin (width k)) : orderOf (y i) = 0 := by
        by_contra hz; simpa [classKey,hK,hz] using hcls i
      have hp := permitted_weights_increasing (hw8 k) (htab k)
      have hmono : StrictMono w := by
        intro i j hij
        have hi : (List.ofFn w).length = width k := List.length_ofFn
        have h := List.pairwise_iff_get.mp hp (i.cast hi.symm) (j.cast hi.symm) hij
        have hval : (slot ⟨k,i⟩).val < (slot ⟨k,j⟩).val := by
          simpa [List.get_eq_getElem] using h
        change (slot ⟨k,i⟩).val+1 < (slot ⟨k,j⟩).val+1
        omega
      exact InfiniteGlobal.all_infinite_matching y hy hzero w hmono hwp
    · let z : Fin (width k) := ⟨0,hwpos k⟩
      let x := y z
      have hinfo (i : Fin (width k)) : orderOf (y i) ≠ 0 ∧ Subgroup.zpowers (y i) = S := by
        have hh := hcls i
        rw [hK] at hh
        by_cases hz : orderOf (y i) = 0 <;> simp [classKey,hz] at hh ⊢
        exact hh
      have hxf : IsOfFinOrder x := by by_contra hf; exact (hinfo z).1 (orderOf_eq_zero_iff.mpr hf)
      have hgroup (i : Fin (width k)) : Subgroup.zpowers (y i) = Subgroup.zpowers x :=
        (hinfo i).2.trans (hinfo z).2.symm
      by_cases hx1 : x = 1
      · have he (i : Fin (width k)) : y i = x := by
          have hg := hgroup i
          have hg' := Subgroup.mem_zpowers (y i)
          rw [hg,hx1,Subgroup.zpowers_one_eq_bot] at hg'
          simpa [hx1] using hg'
        exact ⟨Equiv.refl _, fun i j _ => hy ((he i).trans (he j).symm)⟩
      have horder : 1 < orderOf x := by
        have hn := hxf.orderOf_pos
        have hh : orderOf x ≠ 1 := fun he => hx1 ((orderOf_eq_one_iff).mp he)
        omega
      have hmin := minFac_order_gt_bound 8 h x horder
      apply finite_class_on_table_with_coverage (hwpos k) (hw8 k) y hy x hxf hgroup w (htab k) hwb hmin
      intro hm
      apply prime_bulk hm (hw8 k)
      have hcard : Nat.card {j : Fin 8 // classKey (a j) = classKey x} = width k := by
        rw [Nat.card_congr (Equiv.subtypeEquivRight (fun j =>
          show key j = classKey x ↔ key' j = k from by
            change key j = classKey (y z) ↔ key' j = k
            rw [hcls z]
            exact ⟨fun hh => Subtype.ext (show (key' j).val = k.val from hh),
              fun hh => congrArg Subtype.val hh⟩))]
        exact Nat.card_eq_fintype_card
      apply hrestrict (label ⟨k,z⟩) (hinfo z).1
      change 6 ≤ Nat.card {j : Fin 8 // classKey (a j) = classKey x}
      rw [hcard]
      exact hm
  · intro k l i i' j j' hne hh
    have hp := congrArg classKey hh
    rw [classKey_pow h _ (Nat.succ_pos _) (by have := (slot ⟨k,i⟩).isLt; omega),
        classKey_pow h _ (Nat.succ_pos _) (by have := (slot ⟨l,j⟩).isLt; omega)] at hp
    apply hne
    apply Subtype.ext
    exact (congrArg Subtype.val (hkey k i')).symm.trans
      (hp.trans (congrArg Subtype.val (hkey l j')))

#print axioms distinct_powers_eight_mixed_small_classes
end SunDistinctPowers.EightLocal
