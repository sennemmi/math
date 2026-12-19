import r78_shard_core
import r78_sound_budget

namespace SunDistinctPowers.EightLocal.R78

/- Verify the precomputed table using the already proved ratio-bag interface.
The extra check is small on the triangle-only range d≤437. It avoids a new
equivalence proof between the two superficially different row enumerators. -/
def r78_tabBagOK (t : Tab) : Bool :=
  let bag := SeedChecker.ratioBag t.m t.d
  (List.range t.d).all (fun r => at0 t.sc r == bag.count r)

theorem r78_tabBag_spec (t : Tab) (h : r78_tabBagOK t = true) {r : Nat}
    (hr : r<t.d) : at0 t.sc r = (SeedChecker.ratioBag t.m t.d).count r := by
  unfold r78_tabBagOK at h
  simpa only [beq_iff_eq] using List.all_eq_true.mp h r (List.mem_range.mpr hr)

private theorem r78_residue_cancel {d a u b r : Nat} (hd : 1<d)
    (hv : a*u%d=1) (hb : b<d) (hr : r<d) :
    (a*r)%d=b ↔ r=(b*u)%d := by
  letI : NeZero d := ⟨by omega⟩
  have hc : (a : ZMod d)*(u : ZMod d)=1 := by
    rw [← Nat.cast_mul,← ZMod.natCast_mod (a*u) d,hv,Nat.cast_one]
  have hl : (a*r)%d=b ↔ (a : ZMod d)*(r : ZMod d)=(b : ZMod d) := by
    nth_rewrite 1 [← Nat.mod_eq_of_lt hb]
    change (a*r ≡ b [MOD d]) ↔ _
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  have hh : r=(b*u)%d ↔ (r : ZMod d)=(b : ZMod d)*(u : ZMod d) := by
    nth_rewrite 1 [← Nat.mod_eq_of_lt hr]
    change (r ≡ b*u [MOD d]) ↔ _
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
  rw [hl,hh]
  constructor
  · intro h
    calc
      (r : ZMod d) = ((a:ZMod d)*(u:ZMod d))*(r:ZMod d) := by rw [hc,one_mul]
      _ = ((a:ZMod d)*(r:ZMod d))*(u:ZMod d) := by ac_rfl
      _ = _ := by rw [h]
  · intro h
    rw [h]
    calc
      (a:ZMod d)*((b:ZMod d)*(u:ZMod d)) =
          ((a:ZMod d)*(u:ZMod d))*(b:ZMod d) := by ac_rfl
      _ = _ := by rw [hc,one_mul]

private theorem r78_list_image_count (d a u b : Nat) (l : List Nat)
    (hd : 1<d) (hv : a*u%d=1) (hb : b<d) (hl : ∀ r∈l, r<d) :
    (l.map (fun r => a*r%d)).count b = l.count (b*u%d) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hr := hl r (List.mem_cons_self)
    have ht : ∀ z∈l, z<d := fun z hz => hl z (List.mem_cons_of_mem r hz)
    rw [List.map_cons,List.count_cons,List.count_cons,ih ht]
    have he := r78_residue_cancel hd hv hb hr
    have hbeq : (a*r%d == b) = (r == b*u%d) := by
      rw [Bool.eq_iff_iff]
      simpa only [beq_iff_eq] using he
    have hbeq' : (b == a*r%d) = (b*u%d == r) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq]
      exact ⟨fun h => (he.mp h.symm).symm,fun h => (he.mpr h.symm).symm⟩
    first | rw [hbeq] | rw [hbeq']

theorem r78_table_exact (t : Tab) (ht : r78_tabBagOK t = true)
    (hd : 1<t.d) (hm : t.m<t.d.minFac) {a b : Nat} (hb : b<t.d)
    (ha : a*at0 t.iv a%t.d=1) :
    at0 t.sc (b*at0 t.iv a%t.d) =
      SeedChecker.rowFibreListScore t.m t.d a b := by
  rw [r78_tabBag_spec t ht (Nat.mod_lt _ (by omega))]
  rw [← SeedChecker.ratioBag_count_eq hd hm hb]
  symm
  apply r78_list_image_count _ _ _ _ _ hd ha hb
  intro r hr
  unfold SeedChecker.ratioBag at hr
  obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact Nat.mod_lt _ (by omega)

theorem r78_table_pair (t : Tab) (ht : r78_tabBagOK t = true)
    (hd : 1<t.d) (hm : t.m<t.d.minFac)
    (x : Fin t.m → (ZMod t.d)ˣ) (i j : Fin t.m)
    (hi : (x i : ZMod t.d).val * at0 t.iv (x i : ZMod t.d).val % t.d = 1) :
    at0 t.sc ((x j : ZMod t.d).val * at0 t.iv (x i : ZMod t.d).val % t.d) =
      pairScore (residueCell x) i j := by
  letI : NeZero t.d := ⟨by omega⟩
  rw [r78_table_exact t ht hd hm (ZMod.val_lt _) hi]
  exact r78_row_score hd hm x i j

end SunDistinctPowers.EightLocal.R78
