import SevenEightChainMatching

namespace SunDistinctPowers.EightLocal.SevenEightChains

section Orbit
variable {U : Type*} [CommGroup U] [DecidableEq U]

def Head (S : Finset U) (T z : U) : Prop := z ∈ S ∧ T⁻¹*z ∉ S

structure Prefix (S : Finset U) (T z : U) where
  len : ℕ
  small : len ≤ 8
  inside : ∀ k < len, T^k*z ∈ S
  outside : T^len*z ∉ S

private theorem tiny_power_inj (T : U) (hT : ∀ k, 0 < k → k ≤ 8 → T^k ≠ 1)
    {i j : ℕ} (hi : i ≤ 8) (hj : j ≤ 8) (h : T^i = T^j) : i=j := by
  have ordered (a b : ℕ) (hb : b ≤ 8) (hab : a ≤ b)
      (hpow : T^a = T^b) : a = b := by
    by_contra hne
    have he : T^a * T^(b-a) = T^a * 1 := by
      rw [← pow_add, show a+(b-a)=b by omega, mul_one, hpow]
    exact hT (b-a) (by omega) (by omega) (mul_left_cancel he)
  rcases le_total i j with hle|hle
  · exact ordered i j hj hle h
  · exact (ordered j i hi hle h.symm).symm

private theorem exists_first_absent (S : Finset U) (T z : U)
    (hS : S.card ≤ 8) (hT : ∀ k, 0 < k → k ≤ 8 → T^k ≠ 1) :
    ∃ n, n ≤ 8 ∧ T^n*z ∉ S := by
  classical
  by_contra! h
  let f (i : Fin 9) : {u // u ∈ S} := ⟨T^i.val*z,h i.val (by have := i.isLt; omega)⟩
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.ext (tiny_power_inj T hT
      (by have := i.isLt; omega) (by have := j.isLt; omega)
      (mul_right_cancel (congrArg Subtype.val he)))
  have hb := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin,Fintype.card_coe] at hb
  omega

noncomputable def maxChainPrefix (S : Finset U) (T z : U)
    (hS : S.card ≤ 8) (hT : ∀ k, 0 < k → k ≤ 8 → T^k ≠ 1) : Prefix S T z := by
  classical
  let he := exists_first_absent S T z hS hT
  exact ⟨Nat.find he, (Nat.find_spec he).1,
    (fun k hk => by
      by_contra hn
      exact (Nat.not_le_of_lt hk) (Nat.find_min' he ⟨by have := (Nat.find_spec he).1; omega,hn⟩)),
    (Nat.find_spec he).2⟩

theorem prefix_pos {S : Finset U} {T z : U} (p : Prefix S T z) (hz : z ∈ S) : 0 < p.len := by
  by_contra! he
  have h : p.len = 0 := by omega
  exact p.outside (by simp [h,hz])

private theorem backward_shift (T y : U) {i k : ℕ} (h : i ≤ k) :
    T^i*((T⁻¹)^k*y) = (T⁻¹)^(k-i)*y := by
  rw [← mul_assoc,show (T⁻¹)^k=(T⁻¹)^i*(T⁻¹)^(k-i) by
    rw [← pow_add,show i+(k-i)=k by omega],← mul_assoc]
  simp [←mul_pow]

theorem prefix_cover (S : Finset U) (T : U) (hS : S.card ≤ 8)
    (hT : ∀ k, 0 < k → k ≤ 8 → T^k ≠ 1)
    (y : U) (hy : y ∈ S) :
    ∃ z, Head S T z ∧ ∃ k < (maxChainPrefix S T z hS hT).len, T^k*z=y := by
  have hInv (k : ℕ) (hk : 0 < k) (hk8 : k≤8) : (T⁻¹)^k ≠ 1 := by
    intro he
    apply hT k hk hk8
    simpa only [← inv_pow, inv_inv, inv_one] using congrArg Inv.inv he
  let p := maxChainPrefix S T⁻¹ y hS hInv
  let k := p.len-1
  have hk1 : k+1=p.len := by have := prefix_pos p hy; omega
  let z := (T⁻¹)^k*y
  have hz : Head S T z := by
    refine ⟨p.inside k (by omega),?_⟩
    have he : T⁻¹*z = (T⁻¹)^p.len*y := by
      rw [← hk1,pow_succ']
      simp [z,mul_assoc]
    exact he.symm ▸ p.outside
  refine ⟨z,hz,k,?_,?_⟩
  · let q := maxChainPrefix S T z hS hT
    change k < q.len
    by_contra! hq
    apply q.outside
    rw [show T^q.len*z=(T⁻¹)^(k-q.len)*y from backward_shift T y hq]
    exact p.inside _ (by omega)
  · change T^k * ((T⁻¹)^k * y) = y
    rw [backward_shift T y (le_refl k), Nat.sub_self, pow_zero, one_mul]

private theorem root_positions_ordered {S : Finset U} {T z t : U} (hz : Head S T z)
    (ht : Head S T t) {a b i j : ℕ} (ha : ∀ k<a, T^k*z∈S)
    (hb : ∀ k<b, T^k*t∈S) (hi : i<a) (hj : j<b)
    (he : T^i*z=T^j*t) (h : i ≤ j) : z=t ∧ i=j := by
  have he' : z = T^(j-i)*t := by
    apply mul_left_cancel (a := T^i)
    simpa only [← mul_assoc,← pow_add,show i+(j-i)=j by omega] using he
  by_cases hij : i=j
  · refine ⟨mul_left_cancel (a := T^i) ?_, hij⟩
    exact he.trans (congrArg (fun k : ℕ => T^k*t) hij.symm)
  · exfalso
    apply hz.2
    have hpow : T⁻¹*z = T^(j-i-1)*t := by
      have hsucc : T^(j-i) = T * T^(j-i-1) :=
        (congrArg (fun n : ℕ => T^n) (show j-i = (j-i-1)+1 by omega)).trans
          (pow_succ' T (j-i-1))
      rw [he',hsucc,← mul_assoc,← mul_assoc,inv_mul_cancel,one_mul]
    rw [hpow]
    apply hb
    omega

private theorem root_positions {S : Finset U} {T z t : U} (hz : Head S T z)
    (ht : Head S T t) {a b i j : ℕ} (ha : ∀ k<a, T^k*z∈S)
    (hb : ∀ k<b, T^k*t∈S) (hi : i<a) (hj : j<b)
    (he : T^i*z=T^j*t) : z=t ∧ i=j := by
  rcases le_total i j with h|h
  · exact root_positions_ordered hz ht ha hb hi hj he h
  · obtain ⟨hzt,hij⟩ := root_positions_ordered ht hz hb ha hj hi he.symm h
    exact ⟨hzt.symm,hij.symm⟩

private theorem cover_layout {S : Finset U} {T z t : U}
    (hz : Head S T z) (ht : Head S T t) {a b : ℕ}
    (ha : ∀ k<a, T^k*z∈S) (hb : ∀ k<b, T^k*t∈S)
    (hd : b=0 ∨ z≠t)
    (hc : ∀ y∈S, (∃ i<a, T^i*z=y) ∨ (∃ j<b, T^j*t=y)) :
    ∃ f : Fin (a+b) ≃ {u // u ∈ S},
      ∀ i, (f i).val = layout T a z t i := by
  let f (i : Fin (a+b)) : {u // u ∈ S} := ⟨layout T a z t i,by
    by_cases h : i.val<a
    · simpa [layout,h] using ha i.val h
    · have hi := i.isLt
      simpa [layout,h] using hb (i.val-a) (by omega)⟩
  have hi : Function.Injective f := by
    intro i j e
    have ei := i.isLt
    have ej := j.isLt
    have he := congrArg Subtype.val e
    change layout T a z t i = layout T a z t j at he
    apply Fin.ext
    by_cases il : i.val<a <;> by_cases jl : j.val<a <;> simp only [layout,il,jl,ite_true,ite_false] at he
    · exact (root_positions hz hz ha ha il jl he).2
    · have h := root_positions hz ht ha hb il (by omega : j.val-a<b) he
      rcases hd with hr|hd
      · omega
      · exact (hd h.1).elim
    · have h := root_positions hz ht ha hb jl (by omega : i.val-a<b) he.symm
      rcases hd with hr|hd
      · omega
      · exact (hd h.1).elim
    · have h := (root_positions ht ht hb hb (by omega : i.val-a<b) (by omega : j.val-a<b) he).2
      omega
  have hs : Function.Surjective f := by
    intro y
    rcases hc y.val y.property with ⟨i,hi,he⟩|⟨j,hj,he⟩
    · exact ⟨⟨i,by omega⟩,Subtype.ext (by simpa [f,layout,hi] using he)⟩
    · refine ⟨⟨a+j,by omega⟩,Subtype.ext ?_⟩
      have hh : ¬ a+j<a := by omega
      simpa [f,layout,hh] using he
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun _ => rfl⟩

theorem one_or_two_layout (S : Finset U) (T : U) (hS : S.card = 8)
    (hT : ∀ k, 0 < k → k ≤ 8 → T^k ≠ 1)
    (hsmall : (S.filter fun z => T⁻¹*z ∉ S).card ≤ 2) :
    ∃ (a : ℕ) (z t : U) (f : Fin 8 ≃ {u // u ∈ S}),
      (a=8 ∨ (1 ≤ a ∧ a ≤ 4)) ∧ ∀ i, (f i).val = layout T a z t i := by
  classical
  let R := S.filter fun z => T⁻¹*z ∉ S
  have hR (z : U) : z ∈ R ↔ Head S T z := by simp [R,Head]
  let P (z : U) := maxChainPrefix S T z hS.le hT
  have hf (y : U) (hy : y ∈ S) :
      ∃ z ∈ R, ∃ k < (P z).len, T^k*z=y := by
    obtain ⟨z,hz,k,hk,he⟩ := prefix_cover S T hS.le hT y hy
    exact ⟨z,(hR z).mpr hz,k,hk,he⟩
  obtain ⟨y,hy⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨z,hz,_,_,_⟩ := hf y hy
  have zhead := (hR z).mp hz
  by_cases hsole : ∀ t ∈ R, t=z
  · obtain ⟨e,he⟩ := cover_layout zhead zhead (a:=(P z).len) (b:=0)
      (P z).inside (by simp) (Or.inl rfl) (by
        intro v hv
        obtain ⟨r,hr,k,hk,h⟩ := hf v hv
        obtain rfl := hsole r hr
        exact Or.inl ⟨k,hk,h⟩)
    have hl : (P z).len + 0 = 8 := by
      simpa only [Fintype.card_fin,Fintype.card_coe,hS] using Fintype.card_congr e
    let e' := (finCongr hl.symm).trans e
    refine ⟨_,z,z,e',Or.inl (by omega),?_⟩
    intro j
    exact he ((finCongr hl.symm) j)
  · push_neg at hsole
    obtain ⟨t,ht,htz⟩ := hsole
    have honly (r : U) (hr : r∈R) : r=z ∨ r=t := by
      by_contra! h
      have hs : ({r,z,t} : Finset U) ⊆ R := by
        intro o ho
        rcases Finset.mem_insert.mp ho with rfl|ho
        · exact hr
        rcases Finset.mem_insert.mp ho with rfl|ho
        · exact hz
        · exact Finset.mem_singleton.mp ho ▸ ht
      have hb := Finset.card_le_card hs
      have h3 : ({r,z,t} : Finset U).card=3 := by
        simp [h.1,h.2,Ne.symm htz]
      change R.card ≤ 2 at hsmall
      omega
    have both (zz tt : U) (hzz : Head S T zz) (htt : Head S T tt) (hne : zz≠tt)
        (hord : (P zz).len ≤ (P tt).len)
        (hh : ∀ r∈R, r=zz ∨ r=tt) :
        ∃ (a : ℕ) (z t : U) (f : Fin 8 ≃ {u // u ∈ S}),
          (a=8 ∨ (1 ≤ a ∧ a ≤ 4)) ∧ ∀ i, (f i).val = layout T a z t i := by
      obtain ⟨e,he⟩ := cover_layout hzz htt (P zz).inside (P tt).inside (Or.inr hne) (by
        intro v hv
        obtain ⟨r,hr,k,hk,h⟩ := hf v hv
        rcases hh r hr with rfl|rfl
        · exact Or.inl ⟨k,hk,h⟩
        · exact Or.inr ⟨k,hk,h⟩)
      have hl : (P zz).len + (P tt).len = 8 := by
        simpa only [Fintype.card_fin,Fintype.card_coe,hS] using Fintype.card_congr e
      have hp := prefix_pos (P zz) hzz.1
      let e' := (finCongr hl.symm).trans e
      refine ⟨(P zz).len,zz,tt,e',Or.inr (by omega),?_⟩
      intro i
      exact he ((finCongr hl.symm) i)
    have thead := (hR t).mp ht
    rcases le_total (P z).len (P t).len with h|h
    · exact both z t zhead thead (Ne.symm htz) h honly
    · exact both t z thead zhead htz h (by intro r hr; exact (honly r hr).symm)

end Orbit

#print axioms one_or_two_layout
end SunDistinctPowers.EightLocal.SevenEightChains
