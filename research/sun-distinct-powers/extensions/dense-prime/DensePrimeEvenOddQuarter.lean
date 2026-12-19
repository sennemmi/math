import DensePrimeAntipodalZeroSeam
import DensePrimeAntipodalOddDistance
import DensePrimeBothAntipodal
import DensePrimeEndpointProjection

/-! Dispatch actual two-hole matchings when the cyclic quarter-order is
odd, using the mixed parity and open two-block paths. Only a nonzero
antipodal projected row gap is excluded, exactly the field endpoint
ratio obstruction. -/
namespace DensePrime.EvenOddQuarter

open DensePrime.BinaryCarry DensePrime.ProjectionNormalization DensePrime.TwoHoleTransport

private theorem low_zero_antipodal {h : Nat} (hh : 0<h) {x : ZMod (2*h)}
    (hx : x≠0) (hp : project h x=0) : x=(h:ZMod (2*h)) := by
  obtain ⟨b,eb⟩ := encode_project hh x
  rw [hp,ZMod.val_zero] at eb
  cases b
  · exact (hx (by simpa [encode] using eb.symm)).elim
  · simpa [encode] using eb.symm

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

private theorem even_rep {m r c : Nat} (hr₀ : 0<r) (hr : r<2*m) (hc₀ : 0<c) (hc : c<2*m)
    (hne : r≠c) (he : r%2=c%2) :
    ∃ a, 0<a ∧ a<m ∧ (r+2*a)%(2*m)=c := by
  by_cases hrc : r<c
  · let a := (c-r)/2
    have h : r+2*a=c := by dsimp [a]; omega
    exact ⟨a,by omega,by omega,by rw [h,Nat.mod_eq_of_lt hc]⟩
  · let a := (c+2*m-r)/2
    have h : r+2*a=c+2*m := by dsimp [a]; omega
    exact ⟨a,by omega,by omega,by rw [h,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt hc]⟩

private theorem antipodal_case {m : Nat} (hm : m%2=1) (hbig : 3≤m)
    (C : ZMod (2*(2*m))) (hC : C≠0) :
    Matching (·+·) (0:ZMod (2*(2*m))) ((2*m:Nat):ZMod (2*(2*m))) 0 C := by
  let h := 2*m
  letI : NeZero h := ⟨by dsimp [h]; omega⟩
  by_cases hz : project h C=0
  · have e := low_zero_antipodal (h:=h) (by dsimp [h]; omega) hC hz
    rw [e]
    obtain ⟨hi,hj,hr,hc,hz⟩ := BothAntipodal.both_antipodal_rainbow (h:=h) (by dsimp [h]; omega)
    have H : PathSlots.Rainbow h 0 h 0 h :=
      PathSlots.rainbow_of_index BothAntipodal.row (BothAntipodal.col (by dsimp [h]; omega)) hi hj hr hc hz
    simpa only [Nat.cast_zero] using residue_matching (by dsimp [h]; omega)
      (by dsimp [h]; omega) (by dsimp [h]; omega) (by dsimp [h]; omega) H
  · let c := (project h C).val
    have hc : c<h := ZMod.val_lt _
    have hc₀ : 0<c := by
      by_contra! H
      apply hz
      have e : (project h C).val=0 := by change c=0; omega
      exact (ZMod.natCast_zmod_val (project h C)).symm.trans (by rw [e,Nat.cast_zero])
    obtain ⟨b,hb⟩ := encode_project (h:=h) (by dsimp [h]; omega) C
    have H : PathSlots.Rainbow h 0 h 0 (encode h c b) := by
      by_cases hcE : c%2=0
      · have e : c=2*(c/2) := by omega
        have R := AntipodalZeroSeam.m_odd_even_distance hm (a:=c/2) (by omega) (by dsimp [h] at hc; omega) false b
        change PathSlots.Rainbow h (encode h 0 false) (encode h 0 true) (encode h 0 false) (encode h (2*(c/2)) b) at R
        simpa only [←e,encode,Nat.add_zero,Nat.zero_add,if_true,if_neg (by decide : ¬ (false = true))] using R
      · have e : c=2*(c/2)+1 := by omega
        have R := AntipodalOddDistance.antipodal_odd_distance (m:=m) (b:=c/2) (by omega) (by dsimp [h] at hc; omega) false b
        change PathSlots.Rainbow h (encode h 0 false) (encode h 0 true) (encode h 0 false) (encode h (2*(c/2)+1) b) at R
        simpa only [←e,encode,Nat.add_zero,Nat.zero_add,if_true,if_neg (by decide : ¬ (false = true))] using R
    have R := residue_matching (by dsimp [h]; omega) (by dsimp [h]; omega)
      (by dsimp [h]; omega) (encode_lt hc b) H
    rw [show (encode h c b : ZMod (2*h))=C from hb] at R
    simpa only [Nat.cast_zero] using R

private theorem nondegenerate_case {m : Nat} (hm : m%2=1) (hbig : 3≤m)
    (R C : ZMod (2*(2*m))) (hR : project (2*m) R≠0) (hC : project (2*m) C≠0)
    (hD : project (2*m) R≠project (2*m) C) : Matching (·+·) 0 R 0 C := by
  let h := 2*m
  letI : NeZero h := ⟨by dsimp [h]; omega⟩
  let r := (project h R).val
  let c := (project h C).val
  have hr : r<h := ZMod.val_lt _
  have hc : c<h := ZMod.val_lt _
  have nz {x : ZMod h} (hx : x≠0) : 0<x.val := by
    by_contra! H
    have e : x.val=0 := by omega
    exact hx ((ZMod.natCast_zmod_val x).symm.trans (by simp [e]))
  have hr₀ : 0<r := nz hR
  have hc₀ : 0<c := nz hC
  obtain ⟨ar,ha⟩ := encode_project (h:=h) (by dsimp [h]; omega) R
  obtain ⟨bc,hb⟩ := encode_project (h:=h) (by dsimp [h]; omega) C
  have rainbow : PathSlots.Rainbow h (encode h 0 false) (encode h r ar) (encode h 0 false) (encode h c bc) := by
    by_cases heq : r%2=c%2
    · have hne : r≠c := fun H => hD (ZMod.val_injective h H)
      obtain ⟨a,ha₀,haM,he⟩ := even_rep hr₀ hr hc₀ hc hne heq
      obtain ⟨u,hu⟩ := EvenSeamChoice.odd_exists (a:=r) (n:=m-a) hm
      have HH := EvenTwoBlockLift.nonhalf (b:=u.val) ha₀ haM hr₀ hr
        (by rw [he]; omega) hu (by omega) false ar false bc
      rwa [he] at HH
    · by_cases hre : r%2=0
      · have hl : r=2*(r/2) := by omega
        have hR' : 0<r/2 := by omega
        have hr' : r/2<m := by dsimp [h] at hr; omega
        have hc' : c/2<m := by dsimp [h] at hc; omega
        have HH := MixedParityLift.mixed_parity_rainbow (by omega : 2≤m) hR' hr' hc' false ar false bc
        have hval : c=2*(c/2)+1 := by omega
        simpa only [←hl,←hval] using HH
      · have hl : c=2*(c/2) := by omega
        have hC' : 0<c/2 := by omega
        have hc' : c/2<m := by dsimp [h] at hc; omega
        have hr' : r/2<m := by dsimp [h] at hr; omega
        have HH := MixedParityLift.mixed_parity_rainbow (by omega : 2≤m) hC' hc' hr' false bc false ar
        have hval : r=2*(r/2)+1 := by omega
        have K : PathSlots.Rainbow h (encode h 0 false) (encode h c bc) (encode h 0 false) (encode h r ar) :=
          by simpa only [←hl,←hval] using HH
        obtain ⟨f,hf,fi⟩ := K
        let g := Equiv.ofBijective f hf
        refine ⟨g.symm,g.symm.bijective,?_⟩
        intro x y hxy
        apply g.symm.injective
        apply fi
        have Hx := g.apply_symm_apply x
        have Hy := g.apply_symm_apply y
        change ((g.symm x).val+(g (g.symm x)).val)%(2*h)=
          ((g.symm y).val+(g (g.symm y)).val)%(2*h)
        rw [Hx,Hy,Nat.add_comm (g.symm x).val,Nat.add_comm (g.symm y).val]
        exact hxy
  have H := residue_matching (encode_lt (by dsimp [h]; omega) false) (encode_lt hr ar)
    (encode_lt (by dsimp [h]; omega) false) (encode_lt hc bc) rainbow
  rw [show (encode h r ar : ZMod (2*h))=R from ha,show (encode h c bc : ZMod (2*h))=C from hb] at H
  simpa [encode] using H

/-- Covers the full cyclic branch needed by the prime interval when
p≡5 mod 8. The double-projection exclusion is not applied to a
pair with coincident projected holes. -/
theorem normalized {m : Nat} (hm : m%2=1) (hbig : 3≤m)
    (R C : ZMod (2*(2*m))) (hR : R≠0) (hC : C≠0)
    (hgap : project (2*m) R=0 ∨ 2*project (2*m) R≠0) : Matching (·+·) 0 R 0 C := by
  by_cases hrz : project (2*m) R=0
  · rw [low_zero_antipodal (by omega : 0<2*m) hR hrz]
    exact antipodal_case hm hbig C hC
  · by_cases hcz : project (2*m) C=0
    · rw [low_zero_antipodal (by omega : 0<2*m) hC hcz]
      exact transpose_add (antipodal_case hm hbig R hR)
    · by_cases hEq : project (2*m) R=project (2*m) C
      · apply flip_projected_column
        apply nondegenerate_case hm hbig R (-C) hrz
        · rw [map_neg]; exact neg_ne_zero.mpr hcz
        · intro H
          rw [map_neg,←hEq] at H
          have h₂ : 2*project (2*m) R=0 := by linear_combination H
          exact (hgap.resolve_left hrz) h₂
      · exact nondegenerate_case hm hbig R C hrz hcz hEq

#print axioms normalized

end DensePrime.EvenOddQuarter
