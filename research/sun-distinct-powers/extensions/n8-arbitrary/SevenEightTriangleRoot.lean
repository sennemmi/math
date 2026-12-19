import r78_shard_core
import EightShortObstruction
import EightSeedNormalizeSound

namespace SunDistinctPowers.EightLocal.R78
open SimpleGraph

/-- One checked residue entry; no assumption on a generated table. -/
def CellOK (t : Tab) (r : ℕ) : Prop :=
  (Nat.Coprime r t.d → r*at0 t.iv r % t.d = 1) ∧
  at0 t.sc r = ((rows t.m).filter fun w => w.2*r%t.d == w.1).length ∧
  (0 < at0 t.sc r →
    let a := at0 t.nu r
    let b := at0 t.de r
    (0 < a ∧ a ≤ t.m) ∧ (0 < b ∧ b ≤ t.m) ∧ a≠b ∧ b*r%t.d=a)

theorem cellOK_of_block {t : Tab} {lo n r : ℕ} (h : tabRange t lo n = true)
    (hle : lo ≤ r) (hlt : r < lo+n) : CellOK t r := by
  unfold tabRange at h
  simp only [Bool.and_eq_true] at h
  have hall := h.2
  have hr := List.all_eq_true.mp hall r (List.mem_range'.mpr ⟨r-lo,by omega,by omega⟩)
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,decide_eq_true_eq,ne_eq,
    bne_iff_ne] at hr
  obtain ⟨⟨hiv,hcount⟩,hlab⟩ := hr
  refine ⟨?_,hcount,?_⟩
  · intro hc
    have hg : Nat.gcd r t.d = 1 := hc
    simpa [hg] using hiv
  · intro hs
    rcases hlab with hzero|h
    · omega
    · rcases h with ⟨⟨⟨ha,ha',hb,hb'⟩,hne⟩,hh⟩
      exact ⟨⟨ha,ha'⟩,⟨hb,hb'⟩,hne,hh⟩

theorem triAt_of_block {t : Tab} {Seeds : List (List ℕ)}
    {lo n i : ℕ} (h : triBlock t Seeds lo n = true)
    (hi : lo ≤ i) (hi' : i < lo+n) (hpos : i < (pos t).length)
    {y : ℕ} (hy : y ∈ pos t) : triAt t Seeds (pos t)[i]! y = true := by
  unfold triBlock at h
  have hx : (pos t)[i]! ∈ ((pos t).drop lo).take n := by
    have hj : i-lo < (((pos t).drop lo).take n).length := by
      simp only [List.length_take,List.length_drop]
      omega
    have hv := List.getElem_mem hj
    rw [getElem!_pos (pos t) i hpos]
    simpa only [List.getElem_take,List.getElem_drop,show lo+(i-lo)=i by omega] using hv
  exact List.all_eq_true.mp (List.all_eq_true.mp h _ hx) _ hy

private def quotientUnit {m d : ℕ} (x : Fin m → (ZMod d)ˣ) (a b : Fin m) : (ZMod d)ˣ :=
  x b * (x a)⁻¹
private def qv {m d : ℕ} (x : Fin m → (ZMod d)ˣ) (a b : Fin m) : ℕ :=
  (quotientUnit x a b : ZMod d).val

private theorem table_inverse {t : Tab} (hd : 1<t.d)
    (ht : ∀ r<t.d, CellOK t r) (z : (ZMod t.d)ˣ) :
    (at0 t.iv (z : ZMod t.d).val : ZMod t.d) = ((z⁻¹ : (ZMod t.d)ˣ) : ZMod t.d) := by
  letI : NeZero t.d := ⟨by omega⟩
  let r := (z : ZMod t.d).val
  have hc : Nat.Coprime r t.d := ZMod.val_coe_unit_coprime z
  have hiv := (ht r (ZMod.val_lt _)).1 hc
  have he : (z : ZMod t.d) * (at0 t.iv r : ZMod t.d)=1 := by
    rw [← show (r : ZMod t.d) = (z : ZMod t.d) from ZMod.natCast_zmod_val _,
      ← Nat.cast_mul,← ZMod.natCast_mod (r*at0 t.iv r) t.d,hiv,Nat.cast_one]
  exact (ZMod.inv_eq_of_mul_eq_one _ _ _ he).symm.trans (ZMod.inv_coe_unit z)

private theorem ratio_rescale {t : Tab} (hd : 1<t.d)
    (ht : ∀ r<t.d, CellOK t r)
    (x : Fin t.m → (ZMod t.d)ˣ) (a b c : Fin t.m) :
    (qv x a c * at0 t.iv (qv x a b)) % t.d = qv x b c := by
  letI : NeZero t.d := ⟨by omega⟩
  have he : quotientUnit x a c * (quotientUnit x a b)⁻¹ = quotientUnit x b c := by
    unfold quotientUnit
    group
  have hz : ((qv x a c * at0 t.iv (qv x a b) : ℕ) : ZMod t.d) =
      (quotientUnit x b c : ZMod t.d) := by
    unfold qv
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, table_inverse hd ht (quotientUnit x a b),
      ← Units.val_mul, he]
  simpa only [ZMod.val_natCast, qv] using congrArg ZMod.val hz

private theorem edge_ratio {t : Tab} (hd : 64<t.d) (hm : t.m≤8)
    (hmin : 9<t.d.minFac) (ht : ∀ r<t.d, CellOK t r)
    (x : Fin t.m → (ZMod t.d)ˣ) {a b i j : Fin t.m} (hij : i≠j)
    (he : residueCell x i a = residueCell x j b) :
    qv x a b ∈ pos t ∧
      weight i * at0 t.de (qv x a b) = weight j * at0 t.nu (qv x a b) := by
  letI : NeZero t.d := ⟨by omega⟩
  let r := qv x a b
  have hr : r<t.d := ZMod.val_lt _
  have dr := ht r hr
  have hWi (k : Fin t.m) : 0 < weight k ∧ weight k ≤ t.m := by
    unfold weight
    have := k.isLt
    omega
  have castR : (r : ZMod t.d) = quotientUnit x a b := ZMod.natCast_zmod_val _
  have hMod : (weight j : ZMod t.d)*(r : ZMod t.d) = (weight i : ZMod t.d) := by
    rw [castR]
    calc
      _ = ((weight j : ZMod t.d)*(x b : ZMod t.d))*((x a)⁻¹ : (ZMod t.d)ˣ) := by
        simp only [quotientUnit,Units.val_mul,mul_assoc]
      _ = ((weight i : ZMod t.d)*(x a : ZMod t.d))*((x a)⁻¹ : (ZMod t.d)ˣ) := by
        exact congrArg (fun v : ZMod t.d => v*((x a)⁻¹ : (ZMod t.d)ˣ)) he.symm
      _ = _ := by rw [mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
  have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa [Nat.cast_mul] using hMod : ((weight j*r : ℕ) : ZMod t.d) = (weight i : ZMod t.d))
  have heq : weight j*r%t.d=weight i := by
    change weight j*r%t.d = weight i%t.d at hv
    rw [Nat.mod_eq_of_lt (by have := (hWi i).2; omega : weight i < t.d)] at hv
    exact hv
  have hmrow : (weight i,weight j) ∈ rows t.m := by
    unfold rows
    apply List.mem_flatMap.mpr
    refine ⟨weight i,List.mem_range'.mpr ⟨i.val,i.isLt,by simp [weight,Nat.add_comm]⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨weight j, List.mem_filter.mpr ⟨List.mem_range'.mpr
      ⟨j.val,j.isLt,by simp [weight,Nat.add_comm]⟩,?_⟩,rfl⟩
    simp only [bne_iff_ne]
    intro he
    apply hij
    apply Fin.ext
    unfold weight at he
    omega
  have hpos : 0<at0 t.sc r := by
    have hmem : (weight i,weight j) ∈ ((rows t.m).filter
        (fun w => w.2*r%t.d == w.1)) :=
      List.mem_filter.mpr ⟨hmrow, by simpa using heq⟩
    by_contra! hs
    have hcount := dr.2.1
    have hz : ((rows t.m).filter (fun w => w.2*r%t.d == w.1)).length=0 := by omega
    rw [List.length_eq_zero_iff.mp hz] at hmem
    exact List.not_mem_nil hmem
  refine ⟨List.mem_filter.mpr ⟨List.mem_range.mpr hr,by simpa using hpos⟩,?_⟩
  obtain ⟨⟨hN,hN'⟩,⟨hD,hD'⟩,hne,hRD⟩ := dr.2.2 hpos
  let k : Fin t.m := ⟨at0 t.nu r-1,by omega⟩
  let l : Fin t.m := ⟨at0 t.de r-1,by omega⟩
  have hk : weight k=at0 t.nu r := by change (at0 t.nu r - 1) + 1 = at0 t.nu r; omega
  have hl : weight l=at0 t.de r := by change (at0 t.de r - 1) + 1 = at0 t.de r; omega
  have hM : (weight l : ZMod t.d)*(r : ZMod t.d) = (weight k : ZMod t.d) := by
    rw [hk,hl,← Nat.cast_mul]
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
    exact hRD.trans (Nat.mod_eq_of_lt (by omega)).symm
  have hK : residueCell x k a = residueCell x l b := by
    change (weight k : ZMod t.d)*x a = (weight l : ZMod t.d)*x b
    rw [← hM,castR,mul_assoc,show (quotientUnit x a b : ZMod t.d)*(x a : ZMod t.d) = x b by
      rw [← Units.val_mul]
      congr 1
      simp [quotientUnit,mul_assoc]]
  have he' := ratios_equal hm hd hmin x he hK
  have hh := (div_eq_div_iff (by exact_mod_cast (hWi j).1.ne') (by exact_mod_cast (hWi l).1.ne')).mp he'
  have H : weight i * weight l = weight k * weight j := by exact_mod_cast hh
  simpa [r,hk,hl,mul_comm (at0 t.nu r)] using H

theorem triangle_hits_root {t : Tab} {Seeds : List (List ℕ)}
    (hd : 64 < t.d) (hm : t.m ≤ 8) (hmin : 9<t.d.minFac)
    (ht : ∀ r<t.d, CellOK t r)
    (hcheck : ∀ x∈pos t, ∀ y∈pos t, triAt t Seeds x y = true)
    (x : Fin t.m → (ZMod t.d)ˣ) (hx : Function.Injective x)
    {a b c i j k l p q : Fin t.m} (hab : a≠b) (hbc : b≠c) (hca : c≠a)
    (hA : residueCell x i a = residueCell x j b)
    (hB : residueCell x k b = residueCell x l c)
    (hC : residueCell x p c = residueCell x q a)
    (hbad : weight i * weight k * weight p ≠ weight j * weight l * weight q) :
    ∃ u : Fin t.m, ∃ A∈Seeds, A.toFinset ⊆ Finset.univ.image (qv x u) := by
  letI : NeZero t.d := ⟨by omega⟩
  have hneq : qv x a b ≠ qv x a c := by
    intro h
    have he := (ZMod.val_injective t.d) h
    exact hbc (hx (mul_right_cancel (Units.val_injective he)))
  wlog hs : qv x a b < qv x a c generalizing b c i j k l p q
  · exact this hca.symm hbc.symm hab.symm hC.symm hB.symm hA.symm
      (by simpa [mul_comm,mul_left_comm,mul_assoc] using hbad.symm) hneq.symm (by omega)
  have nonDiag {s v k l : Fin t.m} (hn : s≠v) (h : residueCell x k s=residueCell x l v) : k≠l := by
    intro he
    subst l
    have hu : Nat.Coprime (weight k) t.d :=
      (Nat.coprime_of_lt_minFac (by unfold weight; omega) (by unfold weight; have := k.isLt; omega)).symm
    let W := ZMod.unitOfCoprime (weight k) hu
    have hw' : (W : ZMod t.d) = (weight k : ZMod t.d) := ZMod.coe_unitOfCoprime _ _
    have he : W * x s = W * x v := by
      apply Units.val_injective
      simpa only [Units.val_mul,hw',residueCell,weight] using h
    exact hn (hx (mul_left_cancel he))
  let X := qv x a b
  let Y := qv x a c
  let R := qv x b c
  obtain ⟨hpX,hwx⟩ := edge_ratio hd hm hmin ht x (nonDiag hab hA) hA
  obtain ⟨hpR,hwr⟩ := edge_ratio hd hm hmin ht x (nonDiag hbc hB) hB
  obtain ⟨hpY,hwy⟩ := edge_ratio hd hm hmin ht x (nonDiag hca.symm hC.symm) hC.symm
  have hR : (Y*at0 t.iv X)%t.d = R := ratio_rescale (by omega) ht x a b c
  have hpos : 0<at0 t.sc R := by
    simpa using (List.mem_filter.mp hpR).2
  have hgain : at0 t.nu X*at0 t.nu R*at0 t.de Y ≠
      at0 t.de X*at0 t.de R*at0 t.nu Y := by
    intro he
    apply hbad
    have hN : 0 < at0 t.nu Y := (ht Y (ZMod.val_lt _)).2.2
      (by simpa using (List.mem_filter.mp hpY).2) |>.1.1
    have hD {s : ℕ} (h : s ∈ pos t) : 0<at0 t.de s :=
      (ht s (by simpa using (List.mem_filter.mp h).1)).2.2
        (by simpa using (List.mem_filter.mp h).2) |>.2.1.1
    have hp : at0 t.de X*at0 t.de R*at0 t.nu Y ≠ 0 :=
      (Nat.mul_pos (Nat.mul_pos (hD hpX) (hD hpR)) hN).ne'
    apply mul_right_cancel₀ hp
    change weight i * at0 t.de X = weight j * at0 t.nu X at hwx
    change weight k * at0 t.de R = weight l * at0 t.nu R at hwr
    change weight q * at0 t.de Y = weight p * at0 t.nu Y at hwy
    calc
      _ = (weight i*at0 t.de X)*(weight k*at0 t.de R)*(weight p*at0 t.nu Y) := by ac_rfl
      _ = (weight j*at0 t.nu X)*(weight l*at0 t.nu R)*(weight q*at0 t.de Y) := by rw [hwx,hwr,← hwy]
      _ = weight j*weight l*weight q*(at0 t.nu X*at0 t.nu R*at0 t.de Y) := by ac_rfl
      _ = _ := by rw [he]
  have hbool := hcheck X hpX Y hpY
  unfold triAt at hbool
  rw [hR,if_pos ⟨hs,hpos,hgain⟩] at hbool
  obtain ⟨r,hr,hA⟩ := List.any_eq_true.mp hbool
  let xs : List ℕ := [1,X,Y]
  let A := (xs.map (fun z => z*at0 t.iv r%t.d)).mergeSort
  have hA' : A ∈ Seeds := List.contains_iff_mem.mp hA
  have h1 : qv x a a=1 := by
    have hF : Fact (1<t.d) := ⟨by omega⟩
    letI := hF
    simp [qv,quotientUnit,ZMod.val_one]
  have cover {z : ℕ} (hz : z∈xs) : ∃ v, z=qv x a v := by
    simp only [xs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨a,h1.symm⟩
    · exact ⟨b,rfl⟩
    · exact ⟨c,rfl⟩
  obtain ⟨u,hu⟩ := cover hr
  refine ⟨u,A,hA',?_⟩
  intro s hh
  have hl : s∈xs.map (fun z => z*at0 t.iv r%t.d) := by
    have he : s∈A := List.mem_toFinset.mp hh
    first | simpa [A] using he | exact (List.mergeSort_perm _ _).mem_iff.mp he
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
  obtain ⟨j,hj⟩ := cover hv
  apply Finset.mem_image.mpr
  exact ⟨j,by simp,by rw [hu,hj,ratio_rescale (by omega) ht x a u j]⟩

/-- A checked root in an actual three-edge closed walk with bad rational gain. -/
theorem triangle_walk_hits_root {t : Tab} {Seeds : List (List ℕ)}
    (hd : 64<t.d) (hm : t.m≤8) (hmin : 9<t.d.minFac)
    (ht : ∀ r<t.d, CellOK t r)
    (hcheck : ∀ x∈pos t, ∀ y∈pos t, triAt t Seeds x y = true)
    (x : Fin t.m → (ZMod t.d)ˣ) (hx : Function.Injective x)
    (I J : Fin t.m → Fin t.m → Fin t.m)
    (hIJ : ∀ a b, (residueGraph x).Adj a b → residueCell x (I a b) a = residueCell x (J a b) b)
    {u : Fin t.m} (p : (residueGraph x).Walk u u) (hlen : p.length=3)
    (hbad : walkNumerator (fun a b => weight (I a b)) p ≠
            walkNumerator (fun a b => weight (J a b)) p) :
    ∃ u : Fin t.m, ∃ A∈Seeds, A.toFinset ⊆ Finset.univ.image (qv x u) := by
  cases p with
  | nil => simp at hlen
  | @cons _ b _ e p =>
    cases p with
    | nil => simp at hlen
    | @cons _ c _ e' p =>
      cases p with
      | nil => simp at hlen
      | @cons _ v _ e'' p =>
        have hp : p.Nil := Walk.length_eq_zero_iff.mp (by simp only [Walk.length_cons] at hlen; omega)
        cases hp
        apply triangle_hits_root hd hm hmin ht hcheck x hx e.ne e'.ne e''.ne
          (hIJ _ _ e) (hIJ _ _ e') (hIJ _ _ e'')
        simpa [walkNumerator,mul_assoc] using hbad

theorem qv_image_eq {m d : ℕ} (x : Fin m → (ZMod d)ˣ) (u : Fin m) :
    Finset.univ.image (qv x u) =
      Finset.univ.image (fun i => ((x i * (x u)⁻¹ : (ZMod d)ˣ) : ZMod d).val) := rfl

#print axioms triangle_walk_hits_root
end SunDistinctPowers.EightLocal.R78
