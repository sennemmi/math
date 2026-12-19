import DensePrimeOddPrimitiveTwoHole
import DensePrimeOddSameComplete
import DensePrimeOddIndexCyclicLift
import DensePrimeBothAntipodal

/-! All two-hole matchings in an even cyclic group with odd half-order.
The coprime core is split only by the zero, equal/opposite, or distinct
projected endpoint conditions. Common odd factors are removed by the
explicit two-unused-colour odd-index extension. -/
namespace DensePrime.OddTwoHoleAll

open DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization DensePrime.BinaryCarry
open DensePrime.OddPrimitiveTwoHole DensePrime.OddIndexCyclicLift

private theorem low_zero_antipodal {h : Nat} (hh : 0<h) {x : ZMod (2*h)}
    (hx : x≠0) (hp : project h x=0) : x=(h:ZMod (2*h)) := by
  obtain ⟨b,eb⟩ := encode_project hh x
  rw [hp,ZMod.val_zero] at eb
  cases b
  · exact (hx (by simpa [encode] using eb.symm)).elim
  · simpa [encode] using eb.symm

private theorem both_antipodal {h : Nat} (hh : 3≤h) :
    Matching (·+·) (0 : ZMod (2*h)) (h:ZMod (2*h)) 0 (h:ZMod (2*h)) := by
  obtain ⟨hi,hj,hr,hc,hz⟩ := BothAntipodal.both_antipodal_rainbow hh
  have H : PathSlots.Rainbow h 0 h 0 h :=
    PathSlots.rainbow_of_index BothAntipodal.row (BothAntipodal.col hh) hi hj hr hc hz
  simpa only [Nat.cast_zero] using residue_matching (by omega) (by omega) (by omega) (by omega) H

private theorem one_coprime {h : Nat} (hh : 0<h) {a d : ZMod h} (H : JointPrimitive a d) (ha : a=0) :
    d.val.Coprime h := by
  letI : NeZero h := ⟨by omega⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hph hpd
  apply H p hp hph
  · rw [ha,map_zero]
  · rw [reduce_val]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hpd

private theorem equal_coprime {h : Nat} (hh : 0<h) {a d : ZMod h} (H : JointPrimitive a d) (ha : d=a) :
    a.val.Coprime h := by
  letI : NeZero h := ⟨by omega⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hp hph hpd
  have hz : reduce hph a=0 := by rw [reduce_val]; exact (ZMod.natCast_eq_zero_iff _ _).2 hpd
  exact H p hp hph hz (ha.symm ▸ hz)

private theorem neg_prim {h : Nat} {a d : ZMod h} (H : JointPrimitive a d) : JointPrimitive a (-d) := by
  intro p hp hd ha hb
  rw [map_neg,neg_eq_zero] at hb
  exact H p hp hd ha hb

private theorem prim_swap {h : Nat} {a d : ZMod h} (H : JointPrimitive a d) : JointPrimitive d a :=
  fun p hp hh hd ha => H p hp hh ha hd

private theorem projected_coprime {h : Nat} (hh : 0<h) {x : ZMod (2*h)}
    (hp : (project h x).val.Coprime h) : x.val.Coprime h := by
  letI : NeZero h := ⟨by omega⟩
  letI : NeZero (2*h) := ⟨by omega⟩
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro p hpP hph hpd
  have H : reduce hph (project h x)=0 := by
    rw [show project h x=(x.val:ZMod h) from reduce_val _ x,map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 hpd
  rw [reduce_val] at H
  have hD := Nat.dvd_gcd hph ((ZMod.natCast_eq_zero_iff _ _).mp H)
  have hG : Nat.gcd h (project h x).val=1 := hp.symm
  rw [hG] at hD
  exact hpP.ne_one (Nat.dvd_one.mp hD)

private theorem equal_case {h : Nat} (hh : 3≤h) (ho : h%2=1) (A C : ZMod (2*h))
    (hC : project h C=project h A) (hp : JointPrimitive (project h A) (project h C)) :
    Matching (·+·) 0 A 0 C := by
  let a := (project h A).val
  have ha : a.Coprime h := equal_coprime (by omega) hp hC
  obtain ⟨ar,har⟩ := encode_project (by omega : 0<h) A
  obtain ⟨cr,hcr⟩ := encode_project (by omega : 0<h) C
  have hc' : (encode h a cr:ZMod (2*h))=C := by simpa only [hC,a] using hcr
  have q (b : Bool) : encode h a b=a ∨ encode h a b=a+h := by cases b <;> simp [encode]
  have H := OddSameComplete.odd_equal_unit_gap hh ho ha (q ar) (q cr)
  rwa [har,hc'] at H

/-- Complete primitive layer, including its trivial half-order-one case. -/
theorem primitive_all {h : Nat} (ho : h%2=1) (A C : ZMod (2*h)) (hA : A≠0) (hC : C≠0)
    (hp : JointPrimitive (project h A) (project h C)) : Matching (·+·) 0 A 0 C := by
  by_cases hsmall : h=1
  · subst h
    have a1 := (show ∀ a : ZMod 2, a≠0 → a=1 by decide) A hA
    have c1 := (show ∀ a : ZMod 2, a≠0 → a=1 by decide) C hC
    rw [a1,c1]
    refine ⟨id,Function.bijective_id,?_⟩
    intro x _ _
    exact (((show ∀ a : ZMod 2, a=0 ∨ a=1 by decide) x.val).elim x.property.1 x.property.2).elim
  have hh : 3≤h := by omega
  letI : NeZero (2*h) := ⟨by omega⟩
  by_cases haz : project h A=0
  · have ha' := low_zero_antipodal (by omega : 0<h) hA haz
    by_cases hcz : project h C=0
    · rw [ha',low_zero_antipodal (by omega : 0<h) hC hcz]
      exact both_antipodal hh
    · have R := OddAntipodalUnits.odd_antipodal_unit_gap hh ho (projected_coprime (by omega) (one_coprime (by omega) hp haz))
      simpa only [ha',ZMod.natCast_zmod_val] using R
  · by_cases hcz : project h C=0
    · have hc' := low_zero_antipodal (by omega : 0<h) hC hcz
      have R := OddAntipodalUnits.odd_antipodal_unit_gap hh ho
        (projected_coprime (by omega) (one_coprime (by omega) (prim_swap hp) hcz))
      have HT := transpose R
      have eq : (fun y x : ZMod (2*h) => x+y) = (fun y x => y+x) := by
        funext a b
        exact add_comm _ _
      rw [eq] at HT
      simpa only [hc',ZMod.natCast_zmod_val] using HT
    · by_cases he : project h C=project h A
      · exact equal_case hh ho A C he hp
      · by_cases he' : project h A+project h C=0
        · apply flip_projected_column
          apply equal_case hh ho A (-C)
          · rw [map_neg]
            exact (neg_eq_iff_add_eq_zero).2 (by rwa [add_comm] at he')
          · simpa only [map_neg] using neg_prim hp
        · exact primitive_distinct ho A C hp haz hcz (Ne.symm he) he'

private theorem cast_match {v w a c : Nat} (hv : v=w)
    (H : Matching (·+·) (0:ZMod v) (a:ZMod v) 0 (c:ZMod v)) :
    Matching (·+·) (0:ZMod w) (a:ZMod w) 0 (c:ZMod w) := by
  subst w
  exact H

private theorem extend_scaled {g h a c : Nat} (hg : g%2=1) (hh : 0<h)
    (ha : a<2*h) (hc : c<2*h) (ha₀ : 0<a)
    (H : Matching (·+·) (0:ZMod (2*h)) (a:ZMod (2*h)) 0 (c:ZMod (2*h))) :
    Matching (·+·) (0:ZMod (2*(g*h))) ((g*a:Nat):ZMod (2*(g*h))) 0 ((g*c:Nat):ZMod (2*(g*h))) := by
  letI : NeZero (2*h) := ⟨by omega⟩
  by_cases h1 : g=1
  · have hmod : 2*h=2*(g*h) := by rw [h1,Nat.one_mul]
    have HH := cast_match hmod H
    simpa only [show g*a=a by rw [h1,Nat.one_mul],show g*c=c by rw [h1,Nat.one_mul]] using HH
  · obtain ⟨m,hm,hG⟩ : ∃ m : Nat, 0<m ∧ g=2*m+1 := ⟨g/2,by omega,by omega⟩
    subst g
    have Hₐ : (a:ZMod (2*h))≠0 := by
      intro K
      have K' := congrArg ZMod.val K
      rw [ZMod.val_natCast_of_lt ha,ZMod.val_zero] at K'
      omega
    have Q := cyclic_two_hole hm hh (a:ZMod (2*h)) (c:ZMod (2*h)) Hₐ H
    have Q' : Matching (·+·) (0:ZMod ((2*m+1)*(2*h))) (( (2*m+1)*a:Nat):ZMod ((2*m+1)*(2*h)))
        0 (((2*m+1)*c:Nat):ZMod ((2*m+1)*(2*h))) := by
      simpa only [embed,AddMonoidHom.coe_mk,ZeroHom.coe_mk,ZMod.val_natCast_of_lt ha,ZMod.val_natCast_of_lt hc] using Q
    exact cast_match (by ac_rfl) Q'

/-- Unconditional for every odd half-order, arbitrary original holes. -/
theorem all_normalized {h : Nat} (hh : h%2=1) (A C : ZMod (2*h)) (hA : A≠0) (hC : C≠0) :
    Matching (·+·) 0 A 0 C := by
  letI : NeZero (2*h) := ⟨by omega⟩
  let g := Nat.gcd (Nat.gcd A.val C.val) h
  let b := h/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right _ (by omega)
  have hgD : g∣h := Nat.gcd_dvd_right _ _
  have hgb : g*b=h := by dsimp [b]; rw [Nat.mul_comm]; exact Nat.div_mul_cancel hgD
  obtain ⟨a,ha⟩ := (Nat.gcd_dvd_left (Nat.gcd A.val C.val) h).trans (Nat.gcd_dvd_left A.val C.val)
  obtain ⟨c,hc⟩ := (Nat.gcd_dvd_left (Nat.gcd A.val C.val) h).trans (Nat.gcd_dvd_right A.val C.val)
  have aL : a<2*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    calc
      g*a = A.val := ha.symm
      _ < 2*h := ZMod.val_lt A
      _ = 2*(g*b) := congrArg (fun z : Nat => 2*z) hgb.symm
      _ = g*(2*b) := by ac_rfl
  have cL : c<2*b := by
    apply Nat.lt_of_mul_lt_mul_left (a:=g)
    calc
      g*c = C.val := hc.symm
      _ < 2*h := ZMod.val_lt C
      _ = 2*(g*b) := congrArg (fun z : Nat => 2*z) hgb.symm
      _ = g*(2*b) := by ac_rfl
  have a0 : 0<a := by
    by_contra! H
    have h0 : A.val=0 := by rw [ha,show a=0 by omega,Nat.mul_zero]
    apply hA
    exact (ZMod.natCast_zmod_val A).symm.trans (by simp [h0])
  have c0 : 0<c := by
    by_contra! H
    have h0 : C.val=0 := by rw [hc,show c=0 by omega,Nat.mul_zero]
    apply hC
    exact (ZMod.natCast_zmod_val C).symm.trans (by simp [h0])
  have ho : g%2=1 ∧ b%2=1 := by
    have h' : (g*b)%2=1 := by rw [hgb]; exact hh
    rw [Nat.mul_mod] at h'
    constructor
    · by_contra H
      rw [show g%2=0 by omega,Nat.zero_mul,Nat.zero_mod] at h'
      omega
    · by_contra H
      rw [show b%2=0 by omega,Nat.mul_zero,Nat.zero_mod] at h'
      omega
  have hb : 0<b := by have := ho.2; omega
  letI : NeZero (2*b) := ⟨by omega⟩
  have nozero (u : Nat) (hu : u<2*b) (hu' : 0<u) : (u:ZMod (2*b))≠0 := by
    intro H
    have H' := congrArg ZMod.val H
    rw [ZMod.val_natCast_of_lt hu,ZMod.val_zero] at H'
    omega
  have Pr : JointPrimitive (project b (a:ZMod (2*b))) (project b (c:ZMod (2*b))) := by
    intro p hp hpB hpa hpc
    rw [map_natCast,map_natCast] at hpa hpc
    have hpdA := (ZMod.natCast_eq_zero_iff _ _).mp hpa
    have hpdC := (ZMod.natCast_eq_zero_iff _ _).mp hpc
    have hGA : g*p∣A.val := by rw [ha]; exact Nat.mul_dvd_mul_left g hpdA
    have hGC : g*p∣C.val := by rw [hc]; exact Nat.mul_dvd_mul_left g hpdC
    have hGH : g*p∣h := by rw [←hgb]; exact Nat.mul_dvd_mul_left g hpB
    have hD : g*p∣g := Nat.dvd_gcd (Nat.dvd_gcd hGA hGC) hGH
    have hle := Nat.le_of_dvd hg hD
    have hlt : g<g*p := by
      calc
        g=g*1 := (Nat.mul_one _).symm
        _<g*p := Nat.mul_lt_mul_of_pos_left hp.one_lt hg
    omega
  have H := primitive_all ho.2 (a:ZMod (2*b)) (c:ZMod (2*b)) (nozero a aL a0) (nozero c cL c0) Pr
  have HH := cast_match (congrArg (fun i : Nat => 2*i) hgb) (extend_scaled ho.1 hb aL cL a0 H)
  rwa [←ha,←hc,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at HH

theorem all_two_holes {h : Nat} (hh : h%2=1) (A B C D : ZMod (2*h)) (hab : A≠B) (hcd : C≠D) :
    Matching (·+·) A B C D :=
  normalize_actual (all_normalized hh (B-A) (D-C) (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hcd.symm))

#print axioms primitive_all
#print axioms all_normalized
#print axioms all_two_holes

end DensePrime.OddTwoHoleAll
