import DensePrimeEvenTwoBlockLift
import DensePrimeProjectionNormalization

/-! Actual mixed-parity and noncongruent-mod-four cases. The ordinary
non-half path is enough in the positive even endpoint branch; the
general form explicitly permits the two half-path offsets. -/
namespace DensePrime.EvenDistinctBasic

open DensePrime.TwoHoleTransport DensePrime.BinaryCarry DensePrime.ProjectionNormalization

theorem transpose_add {n : Nat} {a b c d : ZMod n}
    (H : Matching (·+·) a b c d) : Matching (·+·) c d a b := by
  have R := transpose H
  have eq : (fun x y : ZMod n => y+x)=(fun x y => x+y) := by
    funext x y; exact add_comm _ _
  rwa [eq] at R

theorem neg_rep {h : Nat} [NeZero h] {x : ZMod h} (hx : x≠0) :
    (-x).val=h-x.val := by
  have hlt := ZMod.val_lt x
  have hp : 0<x.val := by
    by_contra! H
    have e : x.val=0 := by omega
    exact hx ((ZMod.natCast_zmod_val x).symm.trans (by simp [e]))
  have e : ((h-x.val:Nat):ZMod h)=-x := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]
  rw [←e,ZMod.val_natCast_of_lt (by omega)]

theorem val_pos {h : Nat} [NeZero h] {x : ZMod h} (hx : x≠0) : 0<x.val := by
  by_contra! H
  have e : x.val=0 := by omega
  exact hx ((ZMod.natCast_zmod_val x).symm.trans (by simp [e]))

theorem low_zero_eq_antipodal {h : Nat} (hh : 0<h) {x : ZMod (2*h)}
    (hx : x≠0) (hp : project h x=0) : x=(h:ZMod (2*h)) := by
  obtain ⟨b,eb⟩ := encode_project hh x
  rw [hp,ZMod.val_zero] at eb
  cases b
  · exact (hx (by simpa [encode] using eb.symm)).elim
  · simpa [encode] using eb.symm

theorem mixed {m : Nat} (hm : 2≤m) (R C : ZMod (2*(2*m)))
    (hr : project (2*m) R≠0) (re : (project (2*m) R).val%2=0)
    (co : (project (2*m) C).val%2=1) : Matching (·+·) 0 R 0 C := by
  letI : NeZero (2*m) := ⟨by omega⟩
  let r := (project (2*m) R).val
  let c := (project (2*m) C).val
  have hR : r<2*m := ZMod.val_lt _
  have hC : c<2*m := ZMod.val_lt _
  have hr0 : 0<r := val_pos hr
  have hre : r=2*(r/2) := by change r%2=0 at re; omega
  have hco : c=2*(c/2)+1 := by change c%2=1 at co; omega
  obtain ⟨br,hbr⟩ := encode_project (by omega : 0<2*m) R
  obtain ⟨bc,hbc⟩ := encode_project (by omega : 0<2*m) C
  change (encode (2*m) r br : ZMod (2*(2*m)))=R at hbr
  change (encode (2*m) c bc : ZMod (2*(2*m)))=C at hbc
  have H := mixed_residue hm (by omega : 0<r/2) (by omega : r/2<m)
    (by omega : c/2<m) false br false bc
  rw [←hre,←hco,hbr,hbc] at H
  simpa [encode] using H

private theorem displacement {m x y : Nat} (hm : m%2=0)
    (hx : 0<x) (hy : 0<y) (hxM : x≤m) (hyM : y≤m)
    (he : x%2=0) (he' : y%2=0) (hmod : x%4≠y%4) :
    ∃ a, 0<a ∧ a<m ∧ a%2=1 ∧ 2*(m-a)≠m ∧ (x+2*a)%(2*m)=y := by
  by_cases ht : x<y
  · let a := (y-x)/2
    have hh : x+2*a=y := by dsimp [a]; omega
    refine ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,by dsimp [a]; omega,?_,?_⟩
    · dsimp [a]
      omega
    · rw [hh,Nat.mod_eq_of_lt (by omega)]
  · let a := (y+2*m-x)/2
    have hh : x+2*a=y+2*m := by dsimp [a]; omega
    refine ⟨a,by dsimp [a]; omega,by dsimp [a]; omega,by dsimp [a]; omega,?_,?_⟩
    · dsimp [a]
      omega
    · rw [hh,Nat.add_mod y (2*m) (2*m),Nat.mod_self,Nat.add_zero,Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]

/-- Two positive even representatives at most m but in different
classes modulo four cannot give the half-length path. -/
theorem different_mod_four {m x y : Nat} (hm : m%2=0)
    (hx : 0<x) (hy : 0<y) (hxM : x≤m) (hyM : y≤m)
    (he : x%2=0) (he' : y%2=0) (hmod : x%4≠y%4)
    (R C : ZMod (2*(2*m))) (hr : project (2*m) R=(x:ZMod (2*m)))
    (hc : project (2*m) C=(y:ZMod (2*m))) : Matching (·+·) 0 R 0 C := by
  letI : NeZero (2*m) := ⟨by omega⟩
  obtain ⟨a,ha,haM,haO,hn,Hrel⟩ := displacement hm hx hy hxM hyM he he' hmod
  obtain ⟨b,_,hB⟩ := EvenSeamChoice.even_exact
    (n:=m-a) (a:=x) (by omega) hm (by omega)
  have hb : EvenSeamChoice.Seam m (m-a) x b.val := (hB b).mpr (Or.inl rfl)
  obtain ⟨br,hbr⟩ := encode_project (by omega : 0<2*m) R
  obtain ⟨bc,hbc⟩ := encode_project (by omega : 0<2*m) C
  rw [hr,ZMod.val_natCast_of_lt (by omega : x<2*m)] at hbr
  rw [hc,ZMod.val_natCast_of_lt (by omega : y<2*m)] at hbc
  have H := EvenTwoBlockLift.nonhalf ha haM hx (by omega)
    (by rw [Hrel]; omega) hb hn false br false bc
  rw [Hrel] at H
  have M := residue_matching (encode_lt (by omega : 0<2*m) false)
    (encode_lt (by omega : x<2*m) br) (encode_lt (by omega : 0<2*m) false)
    (encode_lt (by omega : y<2*m) bc) H
  rw [hbr,hbc] at M
  simpa [encode] using M

#print axioms mixed
#print axioms different_mod_four

end DensePrime.EvenDistinctBasic
