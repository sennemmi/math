import DensePrimeEndpointProjection
import DensePrimeEvenUnitScaling
import DensePrimeEvenFourSwap
import DensePrimeEvenEqualLift
import DensePrimeEvenOddQuarter

/-! Equal-up-to-sign projected gaps for even half-order. The central
projected endpoint is excluded by the field ratio, not by assuming that
the gap generates the projected cyclic group. -/
namespace DensePrime.EvenEqualPrimeTransfer

open DensePrime.BinaryCarry DensePrime.TwoHoleTransport DensePrime.ProjectionNormalization
open DensePrime.EndpointProjection

private theorem transpose_add {n : Nat} {a b c d : ZMod n}
    (H : Matching (·+·) a b c d) : Matching (·+·) c d a b := by
  have R := transpose H
  have eq : (fun x y : ZMod n => y+x)=(fun x y => x+y) := by
    funext x y
    exact add_comm _ _
  rwa [eq] at R

private theorem rep_neg {h : Nat} [NeZero h] {x : ZMod h} (hx : x≠0) :
    (-x).val=h-x.val := by
  have hlt := ZMod.val_lt x
  have hpos : 0<x.val := by
    by_contra! H
    have e : x.val=0 := by omega
    exact hx ((ZMod.natCast_zmod_val x).symm.trans (by simp [e]))
  have e : ((h-x.val:Nat):ZMod h)=-x := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]
  rw [←e,ZMod.val_natCast_of_lt (by omega)]

private theorem residue_zero {h b e : Nat} (hh : 0<h) (hb : b<2*h) (he : e<2*h)
    (rain : DensePrime.PathSlots.Rainbow h 0 b 0 e) :
    Matching (·+·) (0 : ZMod (2*h)) (b : ZMod (2*h)) 0 (e : ZMod (2*h)) := by
  simpa only [Nat.cast_zero] using
    (residue_matching (h:=h) (a:=0) (b:=b) (d:=0) (e:=e) (by omega) hb (by omega) he rain)

private theorem equal_unit_actual {m a : Nat} (hm : 2≤m) (ha : a.Coprime (2*m)) :
    Matching (·+·) (0 : ZMod (2*(2*m))) (a : ZMod (2*(2*m))) 0 (a : ZMod (2*(2*m))) := by
  have eq : 2*(2*m)=4*m := by omega
  rw [eq]
  apply DensePrime.EvenUnitScaling.equal_actual ha
  · intro _
    rw [← eq]
    apply residue_zero (h:=2*m) (b:=m+1) (e:=m+1) <;> try omega
    exact DensePrime.EvenBackbone.two_swap_rainbow hm
  · intro ho
    rw [← eq]
    apply residue_zero (h:=2*m) (b:=m+2) (e:=m+2) <;> try omega
    exact DensePrime.EvenFourSwap.four_swap_rainbow (by omega)

/-- Arbitrary high lifts of a common unit projection: unequal high bits
delete an existing scaffold edge, equal high bits use unit scaling. -/
theorem equal_unit_projected {m a : Nat} (hm : 2≤m) (ha : 0<a) (haH : a<2*m)
    (hu : a.Coprime (2*m)) (br bc : Bool) :
    Matching (·+·) (0 : ZMod (2*(2*m))) (encode (2*m) a br : ZMod (2*(2*m)))
      0 (encode (2*m) a bc : ZMod (2*(2*m))) := by
  have hh : (a+2*m).Coprime (2*m) := Nat.coprime_add_self_left.mpr hu
  have edge : Matching (·+·) (0 : ZMod (2*(2*m))) ((a+2*m:Nat) : ZMod (2*(2*m)))
      0 (a : ZMod (2*(2*m))) := by
    have he : DensePrime.EvenBackbone.backbone (2*m) (a+2*m)=a := by
      unfold DensePrime.EvenBackbone.backbone
      split <;> omega
    apply residue_zero (h:=2*m) (b:=a+2*m) (e:=a) <;> try omega
    have H := DensePrime.EvenBackbone.remove_scaffold_edge
      (h:=2*m) (R:=a+2*m) (by omega) (by omega)
    simpa only [he] using H
  cases br <;> cases bc
  · simpa [encode] using equal_unit_actual hm hu
  · simpa [encode] using transpose_add edge
  · simpa [encode] using edge
  · simpa [encode] using equal_unit_actual hm hh

/-- For m even, all common projected distances in 1,…,m−1 are covered:
rotation handles the interior, and m−1 is a unit modulo 2m. -/
private theorem lower_common {m a : Nat} (hm : 4≤m) (he : m%2=0)
    (ha : 0<a) (ham : a<m) (br bc : Bool) :
    Matching (·+·) (0 : ZMod (2*(2*m))) (encode (2*m) a br : ZMod (2*(2*m)))
      0 (encode (2*m) a bc : ZMod (2*(2*m))) := by
  by_cases hi : a+2≤m
  · apply residue_zero (h:=2*m) (b:=encode (2*m) a br) (e:=encode (2*m) a bc)
    · omega
    · exact encode_lt (by omega) _
    · exact encode_lt (by omega) _
    · simpa [encode] using DensePrime.EvenEqualLift.even_equal_rotation_rainbow hm he ha hi false br false bc
  · have hma : m=1+a := by omega
    have h2 : a.Coprime 2 := Nat.coprime_two_right.mpr ⟨a/2, by omega⟩
    have hM : a.Coprime m := by
      rw [hma]
      exact (Nat.coprime_add_self_left.mpr (by simp : (1:Nat).Coprime a)).symm
    exact equal_unit_projected (by omega) ha (by omega) (Nat.coprime_mul_iff_right.mpr ⟨h2,hM⟩) br bc

private theorem low_actual {m : Nat} (hm : 4≤m) (he : m%2=0)
    (R C : ZMod (2*(2*m))) (hEq : project (2*m) R=project (2*m) C)
    (hpos : 0<(project (2*m) R).val) (hlo : (project (2*m) R).val<m) :
    Matching (·+·) 0 R 0 C := by
  obtain ⟨br, hb⟩ := encode_project (by omega : 0<2*m) R
  obtain ⟨bc, hc⟩ := encode_project (by omega : 0<2*m) C
  rw [← hEq] at hc
  simpa only [hb,hc] using lower_common hm he hpos hlo br bc

/-- All even-half-order equal or opposite projected gaps, in the range
m≥3. For odd m use the already standalone odd-quarter construction. -/
theorem equal_or_opposite {m : Nat} (hm : 3≤m) (R C : ZMod (2*(2*m)))
    (hR : R≠0) (hC : C≠0)
    (hz : project (2*m) R≠0) (hc : project (2*m) R≠(m:ZMod (2*m)))
    (hd : 2*project (2*m) R≠0)
    (hSign : project (2*m) R=project (2*m) C ∨
      project (2*m) R=-(project (2*m) C)) : Matching (·+·) 0 R 0 C := by
  letI : NeZero (2*m) := ⟨by omega⟩
  by_cases hOdd : m%2=1
  · exact DensePrime.EvenOddQuarter.normalized hOdd hm R C hR hC (Or.inr hd)
  · have hEven : m%2=0 := by omega
    have hbig : 4≤m := by omega
    have common (D : ZMod (2*(2*m))) (hEq : project (2*m) R=project (2*m) D) :
        Matching (·+·) 0 R 0 D := by
      have hp : 0<(project (2*m) R).val := by
        by_contra! hn
        have hn' : (project (2*m) R).val=0 := by omega
        exact hz ((ZMod.natCast_zmod_val (project (2*m) R)).symm.trans (by simp [hn']))
      have hlt := ZMod.val_lt (project (2*m) R)
      have hne : (project (2*m) R).val≠m := by
        intro hn
        apply hc
        simpa only [hn] using (ZMod.natCast_zmod_val (project (2*m) R)).symm
      by_cases hl : (project (2*m) R).val<m
      · exact low_actual hbig hEven R D hEq hp hl
      · have hN : (project (2*m) (-R)).val=2*m-(project (2*m) R).val := by
          rw [map_neg,rep_neg hz]
        have hEq' : project (2*m) (-R)=project (2*m) (-D) := by simp only [map_neg,hEq]
        have H := low_actual hbig hEven (-R) (-D) hEq' (by omega) (by omega)
        have H₁ : Matching (·+·) 0 (-R) 0 D := flip_projected_column H
        have H₂ : Matching (·+·) 0 D 0 R := flip_projected_column (transpose_add H₁)
        exact transpose_add H₂
    rcases hSign with h | h
    · exact common C h
    · apply flip_projected_column
      exact common (-C) (by simpa only [map_neg] using h)

/-- Primitive-root coordinate dispatcher for a row endpoint ratio 2
or its inverse, with equal-up-to-sign projected gaps. -/
theorem prime_endpoint_equal {p m : Nat} [Fact p.Prime] (hp : 7≤p)
    (hsize : p-1=2*(2*m)) (hm : 3≤m)
    (E : ZMod (2*(2*m)) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (A B C D : ZMod (2*(2*m))) (hab : A≠B) (hcd : C≠D)
    (hr : (↑(E (B-A)):ZMod p)=2 ∨ (↑(E (B-A)):ZMod p)=2⁻¹)
    (hSign : project (2*m) (B-A)=project (2*m) (D-C) ∨
      project (2*m) (B-A)=-(project (2*m) (D-C))) :
    Matching (·*·) (E A) (E B) (E C) (E D) := by
  obtain ⟨hz,hc⟩ := ratio_low_ne_zero_or_half hp hsize E hE (B-A) hr
  have hcentre := hc (by omega : (2*m)%2=0)
  have hh : 2*m/2=m := by omega
  rw [hh] at hcentre
  have hd := ratio_double_low_ne_zero hp hsize E hE (B-A) hr
  have H := equal_or_opposite hm (B-A) (D-C) (sub_ne_zero.mpr (Ne.symm hab))
    (sub_ne_zero.mpr (Ne.symm hcd)) hz hcentre hd hSign
  exact multiplicative_coordinates E hE (normalize_actual H)

/-- Field-facing form: actual deleted units are inputs, and the row
ratio is stated directly in the field. The equal-up-to-sign test uses
the projected primitive-root exponents of the input ratios. -/
theorem prime_endpoint_equal_units {p m : Nat} [Fact p.Prime] (hp : 7≤p)
    (hsize : p-1=2*(2*m)) (hm : 3≤m)
    (E : ZMod (2*(2*m)) ≃ (ZMod p)ˣ) (hE : ∀ x y, E (x+y)=E x*E y)
    (a b c d : (ZMod p)ˣ) (hab : a≠b) (hcd : c≠d)
    (hr : ((b/a : (ZMod p)ˣ):ZMod p)=2 ∨ ((b/a : (ZMod p)ˣ):ZMod p)=2⁻¹)
    (hSign : project (2*m) (E.symm (b/a))=project (2*m) (E.symm (d/c)) ∨
      project (2*m) (E.symm (b/a))=-(project (2*m) (E.symm (d/c)))) :
    Matching (·*·) a b c d := by
  have gap (x y : (ZMod p)ˣ) :
      E (E.symm y-E.symm x)=y/x := by
    have hf : E (E.symm y-E.symm x) * x=y := by
      calc
        E (E.symm y-E.symm x) * x =
            E (E.symm y-E.symm x) * E (E.symm x) :=
          congrArg (fun z => E (E.symm y-E.symm x)*z) (E.apply_symm_apply x).symm
        _=y := by rw [← hE, sub_add_cancel, E.apply_symm_apply]
    calc
      E (E.symm y-E.symm x) = (E (E.symm y-E.symm x)*x)/x := by simp
      _=y/x := by rw [hf]
  have gap' (x y : (ZMod p)ˣ) : E.symm y-E.symm x=E.symm (y/x) := by
    apply E.injective
    rw [gap, E.apply_symm_apply]
  have ha' : E.symm a≠E.symm b := fun H => hab (E.symm.injective H)
  have hc' : E.symm c≠E.symm d := fun H => hcd (E.symm.injective H)
  have H := prime_endpoint_equal hp hsize hm E hE (E.symm a) (E.symm b)
    (E.symm c) (E.symm d) ha' hc' (by simpa only [gap] using hr)
    (by rw [gap' a b, gap' c d]; exact hSign)
  simpa only [E.apply_symm_apply] using H

#print axioms equal_unit_projected
#print axioms equal_or_opposite
#print axioms prime_endpoint_equal
#print axioms prime_endpoint_equal_units

end DensePrime.EvenEqualPrimeTransfer
