import DensePrimeEvenModFourResources
import DensePrimeEvenModFourWitness

/-! Turn each exact low-colour witness into a path in the full
triangle-incidence graph. The two free colours are excluded from
resource vertices, and all actual resources are reached. -/
namespace DensePrime.EvenModFourIncidence

open DensePrime.EvenModFourColours DensePrime.EvenModFourResources
open DensePrime.EvenModFourWitness
open DensePrime.IncidenceParity

private theorem rev {a n r : Nat} {D : Data a n r} {x y : Vert a n r}
    (e : Walk D x y) : Walk D y x := DensePrime.OddPathConnectivity.reach_symm e

private theorem symm_shape (s N : Nat) : U (2*s) (2*N)=2*(s+2*N) := by unfold U; omega

def Z {a n r : Nat} (D : Data a n r) (k : Nat) : Vert a n r :=
  let i : Fin (H a n) := ⟨2*(k%(a+n))+1,by
    have Ha := D.ha
    have Hn := D.hn
    have hh := Nat.mod_lt k (by omega : 0<a+n)
    unfold H; omega⟩
  zn ⟨i,by dsimp [i]; omega⟩

def seamTriangle {a n r : Nat} (D : Data a n r) : Tri a n r :=
  ofRaw (true,2*n+1) (by
    have Ha := D.ha
    have Hn := D.hn
    change 2*n+1<H a n ∧ 2*n+1≠0
    unfold H; constructor <;> omega)

theorem seam_raw {a n r : Nat} (D : Data a n r) :
    raw (seamTriangle D)=(true,2*n+1) := rfl

theorem colour_to_Z {a n r k : Nat} (D : Data a n r) {e : Tri a n r}
    (hk : k<a+n) (h : (zi D e).val=2*k+1) :
    Walk D (tn e) (Z D k) := by
  have hz : (zi D e).val≠2*(r%(a+n)) ∧ (zi D e).val≠2*a := by omega
  have hp := colour D e hz
  have H' : zn (⟨zi D e,hz⟩ : DoubleColour a n r) = Z D k := by
    unfold Z
    congr 1
    apply Subtype.ext
    apply Fin.ext
    change (zi D e).val = 2*(k%(a+n))+1
    rw [h,Nat.mod_eq_of_lt hk]
  rwa [H'] at hp

private theorem cstep {a n r : Nat} (D : Data a n r) {e f : Tri a n r}
    (hc : ci D e=ci D f) : Walk D (tn e) (tn f) := by
  have L := column D e
  rw [hc] at L
  exact .join L (rev (column D f))

private theorem rstep {a n r : Nat} (D : Data a n r) {e f : Tri a n r}
    (hr : ri e=ri f) : Walk D (tn e) (tn f) := by
  have H' : rkey e=rkey f := Subtype.ext hr
  have L := row D e
  rw [H'] at L
  exact .join L (rev (row D f))

/-- Unfold an actual row witness to the outgoing and incoming path
triangles, then attach them to the correctly contracted colour nodes. -/
theorem real_witness {s N r i j : Nat} (D : Data (2*s) (2*N) r)
    (W : RowWitness s N r i j) : Walk D (Z D i) (Z D j) := by
  obtain ⟨x,hx,hxr,hx₀,hy,hyA,hy₀,odd₁,odd₂,hij⟩ := W
  have Ha := D.ha
  have Hn := D.hn
  have shape : H (2*s) (2*N)=4*(s+N) := by unfold H; omega
  let y := rot s N x
  have hyB : y<4*(s+N) := hy
  let v := EvenModFourPath.prev (2*s) (2*N) y
  have hv : v<H (2*s) (2*N) := EvenModFourPath.prev_lt (by omega) (by omega) (by omega)
  have nextv : EvenModFourPath.next (2*s) (2*N) v=y :=
    EvenModFourPath.next_prev (by omega) (by omega) (by omega)
  let f : Tri (2*s) (2*N) r := ofRaw (false,x) ⟨by omega,hxr⟩
  let e : Tri (2*s) (2*N) r := ofRaw (true,x) ⟨by omega,hx₀⟩
  let g : Tri (2*s) (2*N) r := ofRaw (true,v) ⟨hv,hy₀⟩
  have hg : ci D f=ci D g := by
    apply Fin.ext
    change EvenModFourRotation.rotate (2*s) (U (2*s) (2*N)) x =
      EvenModFourPath.next (2*s) (2*N) v
    rw [nextv,symm_shape]
    rfl
  have eg : Walk D (tn e) (tn g) := .join (rstep D (show ri e=ri f from rfl)) (cstep D hg)
  have eTag : (zi D e).val=2*outTag s N x+1 := by
    change (x+EvenModFourPath.next (2*s) (2*N) x)%H (2*s) (2*N)=_
    have hb := EvenModFourPath.next_lt (a:=2*s) (n:=2*N) (by omega) (by omega)
      (by omega : x<2*(2*s+2*N))
    rw [odd_tag (by omega) (by omega)]
    simp only [outTag,show 2*s+2*N=2*(s+N) by omega]
  have gTag : (zi D g).val=2*inTag s N y+1 := by
    change (v+EvenModFourPath.next (2*s) (2*N) v)%H (2*s) (2*N)=_
    have hp : (v+y)%2=1 := by
      change (y+v)%2≠0 at odd₂
      omega
    rw [nextv,odd_tag (by omega) hp,Nat.add_comm v y]
    simp only [inTag,v,show 2*s+2*N=2*(s+N) by omega]
  have out_lt : outTag s N x<2*s+2*N := by
    simpa only [outTag,show 2*s+2*N=2*(s+N) by omega] using
      (Nat.mod_lt ((x+EvenModFourPath.next (2*s) (2*N) x)/2) (by omega : 0<2*(s+N)))
  have in_lt : inTag s N y<2*s+2*N := by
    simpa only [inTag,show 2*s+2*N=2*(s+N) by omega] using
      (Nat.mod_lt ((y+EvenModFourPath.prev (2*s) (2*N) y)/2) (by omega : 0<2*(s+N)))
  rcases hij with ⟨hi,hj⟩|⟨hi,hj⟩
  · rw [hi] at out_lt eTag
    rw [hj] at in_lt gTag
    exact .join (rev (colour_to_Z D out_lt eTag)) (.join eg (colour_to_Z D in_lt gTag))
  · rw [hi] at out_lt eTag
    rw [hj] at in_lt gTag
    exact .join (rev (colour_to_Z D in_lt gTag)) (.join (rev eg) (colour_to_Z D out_lt eTag))

/-- Reaching every odd colour and the single path seam suffices to reach
all triangles and resources. This assertion carries no assumed global
connectedness. -/
theorem connected_from_tags {a n r : Nat} (D : Data a n r) (hrsep : r≠2*a)
    (hTags : ∀ k, k<a+n → Walk D (Z D 0) (Z D k))
    (hSeam : Walk D (Z D 0) (tn (seamTriangle D))) :
    ∀ v, Walk D v none := by
  have Ha := D.ha
  have Hn := D.hn
  have shape : H a n=2*(a+n) := rfl
  have H0 : 0<H a n := by omega
  have right (e : Tri a n r) (he : (raw e).1=true) : Walk D (tn e) (Z D 0) := by
    let x := (raw e).2
    have hx : x<H a n := e.property.1
    have hx₀ : x≠0 := by
      have h := e.property.2
      change (if (raw e).1 then x≠0 else x≠r) at h
      simpa only [he,if_true] using h
    by_cases hs : x=2*n+1
    · have eq : e=seamTriangle D := raw_inj (Prod.ext he hs)
      rw [eq]
      exact rev hSeam
    · have hp : (x+EvenModFourPath.next a n x)%2=1 := by
        have h := EvenModFourPath.parity_iff (by omega : 0<a) (by omega : 0<n) hx hx₀
        have h' : ¬(x+EvenModFourPath.next a n x)%2=0 := fun e => hs (h.mp e)
        omega
      have hN := EvenModFourPath.next_lt (by omega : 0<a) (by omega : 0<n) hx
      let k := ((x+EvenModFourPath.next a n x)/2)%(a+n)
      have hk : k<a+n := Nat.mod_lt _ (by omega)
      have hZ : (zi D e).val=2*k+1 := by
        change label a n (raw e)=_
        unfold label col
        simp only [he, if_true]
        change (x+EvenModFourPath.next a n x)%H a n = 2*k+1
        exact odd_tag (m:=a+n) (x:=x+EvenModFourPath.next a n x) (by omega) hp
      exact .join (colour_to_Z D hk hZ) (rev (hTags k hk))
  have triangles (e : Tri a n r) : Walk D (tn e) (Z D 0) := by
    by_cases he : (raw e).1=true
    · exact right e he
    · have hb : (raw e).1=false := Bool.eq_false_of_not_eq_true he
      by_cases hx : (ri e).val=0
      · have hC : (ci D e).val≠2*a := by
          change col a n (raw e)≠2*a
          unfold col
          have hh : (raw e).2=0 := hx
          simp only [hb,hh,Bool.false_eq_true,if_false]
          rw [EvenModFourRotation.rotate_outside (Or.inl (by omega : 0<a)) (by unfold U; omega)]
          omega
        obtain ⟨f,hf,hcol⟩ := (col_has D (ci D e) true).mp hC
        exact .join (cstep D hcol.symm) (right f hf)
      · obtain ⟨f,hf,hr⟩ := (row_has (ri e) true).mp hx
        exact .join (rstep D hr.symm) (right f hf)
  have ar : a+(a+n)≠r := by
    intro e
    have hd := D.distinct
    rw [←e,Nat.add_mod a (a+n) (a+n),Nat.mod_self,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : a<a+n)] at hd
    exact hd rfl
  obtain ⟨tL,tZ⟩ := even_label D (by omega : a+(a+n)<H a n) ar (by omega)
  let f := ofRaw (evenSource a n (a+(a+n))) tL
  have fZ : (zi D f).val=2*a := by
    change label a n (evenSource a n (a+(a+n)))=_
    rw [tZ,show 2*(a+(a+n))=2*a+H a n by omega,
      Nat.add_mod (2*a) (H a n) (H a n),Nat.mod_self,Nat.add_zero,Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 2*a<H a n)]
  have hroot : Walk D (Z D 0) none :=
    .join (rev (triangles f)) (free_colour D f (Or.inr fZ))
  intro v
  cases v with
  | none => exact .refl _
  | some v =>
    apply (fun H : Walk D (some v) (Z D 0) => Reach.join H hroot)
    rcases v with e | ((x) | (y | z))
    · exact triangles e
    · obtain ⟨f,hR⟩ : ∃ f : Tri a n r, ri f=x.val := by
        rcases x.property with H|H
        · obtain ⟨f,_,hf⟩ := (row_has x.val true).mp H
          exact ⟨f,hf⟩
        · obtain ⟨f,_,hf⟩ := (row_has x.val false).mp H
          exact ⟨f,hf⟩
      have e : rkey f=x := Subtype.ext hR
      have O := row D f
      rw [e] at O
      exact .join (rev O) (triangles f)
    · obtain ⟨f,hC⟩ : ∃ f : Tri a n r, ci D f=y := by
        by_cases yc : y.val=2*a
        · obtain ⟨f,_,hf⟩ := (col_has D y false).mp (fun e => hrsep (e.symm.trans yc))
          exact ⟨f,hf⟩
        · obtain ⟨f,_,hf⟩ := (col_has D y true).mp yc
          exact ⟨f,hf⟩
      have O := column D f
      rw [hC] at O
      exact .join (rev O) (triangles f)
    · have hz := z.val.isLt
      obtain ⟨f,hz'⟩ : ∃ f : Tri a n r, zi D f=z.val := by
        let i := z.val.val/2
        have hi : i<a+n := by omega
        by_cases e : z.val.val%2=0
        · have neR : i≠r := by
            intro h
            have hiR : r<a+n := by omega
            have zP := z.property.1
            have hii : r%(a+n)=i := (Nat.mod_eq_of_lt hiR).trans h.symm
            have zP' : z.val.val≠2*i := fun E => zP (E.trans (congrArg (2*·) hii.symm))
            apply zP'
            omega
          have neA : i≠a := by
            intro h
            apply z.property.2
            omega
          have Q := even_label D (by omega : i<H a n) neR neA
          refine ⟨ofRaw (evenSource a n i) Q.1,Fin.ext ?_⟩
          change label a n (evenSource a n i)=z.val.val
          rw [Q.2,Nat.mod_eq_of_lt (by omega : 2*i<H a n)]
          omega
        · have hi' : oddIndex a n i<a+n := Nat.mod_lt _ (by omega)
          have Q := odd_label D (by omega : oddIndex a n i<H a n)
          refine ⟨ofRaw (oddSource a n (oddIndex a n i)) Q.1,Fin.ext ?_⟩
          change label a n (oddSource a n (oddIndex a n i))=z.val.val
          rw [Q.2,oddIndex_tag (by omega : 0<a) hi]
          omega
      have hc : (zi D f).val≠2*(r%(a+n)) ∧ (zi D f).val≠2*a := by rw [hz']; exact z.property
      have O := colour D f hc
      have Ee : (⟨zi D f,hc⟩ : DoubleColour a n r)=z := Subtype.ext hz'
      rw [Ee] at O
      exact .join (rev O) (triangles f)

#print axioms real_witness
#print axioms connected_from_tags

end DensePrime.EvenModFourIncidence
