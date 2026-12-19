import r78_sound_scalar_core

namespace SunDistinctPowers.EightLocal.R78
open scoped BigOperators

theorem r78_unit_val_coprime {d : Nat} (hd : 1<d) (u : (ZMod d)ˣ) :
    Nat.Coprime (u : ZMod d).val d := by
  letI : NeZero d := ⟨by omega⟩
  exact ZMod.val_coe_unit_coprime u

theorem r78_modular_valPair (t : Tab) (ht : r78_tabBagOK t = true)
    (hv : r78_ivOK t = true) (hd : 1<t.d) (hm : t.m<t.d.minFac)
    (x : Fin t.m → (ZMod t.d)ˣ) (hx : Function.Injective x) (i j : Fin t.m) :
    r78_valPair t (x i : ZMod t.d).val (x j : ZMod t.d).val =
      min 2 (pairScore (residueCell x) i j) := by
  letI : NeZero t.d := ⟨by omega⟩
  let a := (x i : ZMod t.d).val
  let b := (x j : ZMod t.d).val
  have va : a<t.d := ZMod.val_lt _
  have vb : b<t.d := ZMod.val_lt _
  have ha := r78_iv_spec t hv va (r78_unit_val_coprime hd (x i))
  have hb := r78_iv_spec t hv vb (r78_unit_val_coprime hd (x j))
  by_cases he : a=b
  · have hij : i=j := hx (Units.val_injective ((ZMod.val_injective t.d) he))
    subst j
    simp [r78_valPair,pairScore]
  · change (if a=b then 0 else min 2 (at0 t.sc (max a b*at0 t.iv (min a b)%t.d))) = _
    rw [if_neg he]
    rcases le_total a b with h|h
    · rw [min_eq_left h,max_eq_right h,r78_table_pair t ht hd hm x i j ha]
    · rw [min_eq_right h,max_eq_left h,r78_table_pair t ht hd hm x j i hb,pairScore_symm]

theorem r78_image_score (t : Tab) (ht : r78_tabBagOK t = true)
    (hv : r78_ivOK t = true) (hd : 1<t.d) (hm : t.m<t.d.minFac)
    (x : Fin t.m → (ZMod t.d)ˣ) (hx : Function.Injective x) :
    directedScore (r78_valPair t) (Finset.univ.image fun i => (x i : ZMod t.d).val) =
      directedScore (fun i j => min 2 (pairScore (residueCell x) i j)) Finset.univ := by
  letI : NeZero t.d := ⟨by omega⟩
  let f (i : Fin t.m) := (x i : ZMod t.d).val
  have hf : Function.Injective f := fun _ _ h => hx (Units.val_injective ((ZMod.val_injective t.d) h))
  unfold directedScore
  rw [Finset.sum_image hf.injOn]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_image hf.injOn]
  exact Finset.sum_congr rfl (fun j _ => r78_modular_valPair t ht hv hd hm x hx i j)

end SunDistinctPowers.EightLocal.R78
