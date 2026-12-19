import DensePrimeEvenModFourIncidence
import DensePrimeEvenModFourAnchors

/-! Convert the exact fixed-edge witnesses to walks on the actual
triangle-incidence graph. The even seam has its own path triangle,
not an artificial odd-colour vertex. -/
namespace DensePrime.EvenModFourAnchorWalk

open DensePrime.EvenModFourColours DensePrime.EvenModFourResources
open DensePrime.EvenModFourIncidence DensePrime.EvenModFourAnchors
open DensePrime.EvenModFourWitness DensePrime.IncidenceParity

private theorem rev {a n r : Nat} {D : Data a n r} {x y : Vert a n r}
    (h : Walk D x y) : Walk D y x :=
  DensePrime.OddPathConnectivity.reach_symm h

private theorem row_step {a n r : Nat} (D : Data a n r) {e f : Tri a n r}
    (h : ri e=ri f) : Walk D (tn e) (tn f) := by
  have hk : rkey e=rkey f := Subtype.ext h
  have he := row D e
  rw [hk] at he
  exact .join he (rev (row D f))

private theorem col_step {a n r : Nat} (D : Data a n r) {e f : Tri a n r}
    (h : ci D e=ci D f) : Walk D (tn e) (tn f) := by
  have he := column D e
  rw [h] at he
  exact .join he (rev (column D f))

private theorem shape (s N : Nat) : U (2*s) (2*N)=2*(s+2*N) := by unfold U; omega
private theorem period (s N : Nat) : 2*s+2*N=2*(s+N) := by omega

private theorem first_colour {s N r x : Nat} (D : Data (2*s) (2*N) r)
    {f : Tri (2*s) (2*N) r} (hf : raw f=(false,x)) (Hf : LiveFirst s N r x)
    (odd : (x+rot s N x)%2≠0) : Walk D (tn f) (Z D (firstTag s N x)) := by
  have ⟨hx,_,hy⟩ := Hf
  have ha := D.ha
  have hn := D.hn
  have hk : firstTag s N x<2*s+2*N := by
    unfold firstTag
    rw [period]
    exact Nat.mod_lt _ (by omega)
  have ht : (zi D f).val=2*firstTag s N x+1 := by
    change label (2*s) (2*N) (raw f)=_
    rw [hf]
    change (x+EvenModFourRotation.rotate (2*s) (U (2*s) (2*N)) x)%H (2*s) (2*N)=_
    rw [shape]
    change (x+rot s N x)%H (2*s) (2*N)=_
    rw [odd_tag (by omega) (by omega)] <;> simp only [firstTag,period]
  exact colour_to_Z D hk ht

private theorem out_colour {s N r x : Nat} (D : Data (2*s) (2*N) r)
    {e : Tri (2*s) (2*N) r} (he : raw e=(true,x))
    (hx : x<4*(s+N)) (odd : (x+EvenModFourPath.next (2*s) (2*N) x)%2≠0) :
    Walk D (tn e) (Z D (outTag s N x)) := by
  have ha := D.ha
  have hn := D.hn
  have hy := EvenModFourPath.next_lt (a:=2*s) (n:=2*N)
    (by omega) (by omega) (by omega : x<2*(2*s+2*N))
  have hk : outTag s N x<2*s+2*N := by
    unfold outTag
    rw [period]
    exact Nat.mod_lt _ (by omega)
  have ht : (zi D e).val=2*outTag s N x+1 := by
    change label (2*s) (2*N) (raw e)=_
    rw [he]
    change (x+EvenModFourPath.next (2*s) (2*N) x)%H (2*s) (2*N)=_
    rw [odd_tag (by omega) (by omega)] <;> simp only [outTag,period]
  exact colour_to_Z D hk ht

private theorem in_colour {s N r y : Nat} (D : Data (2*s) (2*N) r)
    {g : Tri (2*s) (2*N) r}
    (hg : raw g=(true,EvenModFourPath.prev (2*s) (2*N) y))
    (hy : y<4*(s+N)) (odd : (y+EvenModFourPath.prev (2*s) (2*N) y)%2≠0) :
    Walk D (tn g) (Z D (inTag s N y)) := by
  have ha := D.ha
  have hn := D.hn
  let v := EvenModFourPath.prev (2*s) (2*N) y
  have hv : v<2*(2*s+2*N) := EvenModFourPath.prev_lt (by omega) (by omega) (by omega)
  have hnext : EvenModFourPath.next (2*s) (2*N) v=y :=
    EvenModFourPath.next_prev (by omega) (by omega) (by omega)
  have hk : inTag s N y<2*s+2*N := by
    unfold inTag
    rw [period]
    exact Nat.mod_lt _ (by omega)
  have ht : (zi D g).val=2*inTag s N y+1 := by
    change label (2*s) (2*N) (raw g)=_
    rw [hg]
    change (v+EvenModFourPath.next (2*s) (2*N) v)%H (2*s) (2*N)=_
    rw [hnext,Nat.add_comm v y]
    have odd' : (y+v)%2=1 := by
      change (y+v)%2≠0 at odd
      omega
    rw [odd_tag (by omega) odd'] <;> simp only [inTag,v,period]
  exact colour_to_Z D hk ht

/-- A crossing triangle's own odd colour reaches the odd colour of
the actual incoming second-layer arrow with the same column. -/
theorem first_in {s N r i j : Nat} (D : Data (2*s) (2*N) r)
    (W : FirstIn s N r i j) : Walk D (Z D i) (Z D j) := by
  obtain ⟨x,Hf,Hi,hodd,hi,hj⟩ := W
  obtain ⟨hx,hxr,hy⟩ := Hf
  obtain ⟨_,hv₀,hodd'⟩ := Hi
  have ha := D.ha
  have hn := D.hn
  let y := rot s N x
  let v := EvenModFourPath.prev (2*s) (2*N) y
  have hv : v<H (2*s) (2*N) := EvenModFourPath.prev_lt (by omega) (by omega) (by omega)
  have hnext : EvenModFourPath.next (2*s) (2*N) v=y :=
    EvenModFourPath.next_prev (by omega) (by omega) (by omega)
  let f : Tri (2*s) (2*N) r := ofRaw (false,x) ⟨show x < H (2*s) (2*N) from by unfold H; omega,hxr⟩
  let g : Tri (2*s) (2*N) r := ofRaw (true,v) ⟨hv,hv₀⟩
  have hcol : ci D f=ci D g := by
    apply Fin.ext
    change EvenModFourRotation.rotate (2*s) (U (2*s) (2*N)) x =
      EvenModFourPath.next (2*s) (2*N) v
    rw [hnext,shape] <;> rfl
  have F := first_colour D (x:=x) (f:=f) rfl ⟨hx,hxr,hy⟩ hodd
  have G := in_colour D (y:=rot s N x) (g:=g) rfl hy hodd'
  rw [hi] at F
  rw [hj] at G
  exact .join (rev F) (.join (col_step D hcol) G)

/-- A crossing triangle's odd colour reaches the second triangle with
the same row, and therefore its actual odd colour as well. -/
theorem first_out {s N r i j : Nat} (D : Data (2*s) (2*N) r)
    (W : FirstOut s N r i j) : Walk D (Z D i) (Z D j) := by
  obtain ⟨x,Hf,Ho,hodd,hi,hj⟩ := W
  obtain ⟨hx,hxr,hy⟩ := Hf
  obtain ⟨hx₀,hodd'⟩ := Ho
  let f : Tri (2*s) (2*N) r := ofRaw (false,x) ⟨show x < H (2*s) (2*N) from by unfold H; omega,hxr⟩
  let e : Tri (2*s) (2*N) r := ofRaw (true,x) ⟨show x < H (2*s) (2*N) from by unfold H; omega,hx₀⟩
  have F := first_colour D (x:=x) (f:=f) rfl ⟨hx,hxr,hy⟩ hodd
  have G := out_colour D (x:=x) (e:=e) rfl hx hodd'
  rw [hi] at F
  rw [hj] at G
  exact .join (rev F) (.join (row_step D (show ri f=ri e from rfl)) G)

/-- The matching low column of the seam is reached without giving its
even colour an odd-colour node. -/
theorem seam_in {s N r i : Nat} (D : Data (2*s) (2*N) r)
    (W : SeamIn s N r i) : Walk D (Z D i) (tn (seamTriangle D)) := by
  obtain ⟨x,⟨hx,hxr,_⟩,⟨hx₀,hodd⟩,hcol,_,hi⟩ := W
  have ha := D.ha
  have hn := D.hn
  let f : Tri (2*s) (2*N) r := ofRaw (false,x) ⟨show x < H (2*s) (2*N) from by unfold H; omega,hxr⟩
  let e : Tri (2*s) (2*N) r := ofRaw (true,x) ⟨show x < H (2*s) (2*N) from by unfold H; omega,hx₀⟩
  have hc : ci D f=ci D (seamTriangle D) := by
    apply Fin.ext
    change col (2*s) (2*N) (raw f)=col (2*s) (2*N) (raw (seamTriangle D))
    rw [seam_raw]
    change EvenModFourRotation.rotate (2*s) (U (2*s) (2*N)) x=
      EvenModFourPath.next (2*s) (2*N) (2*(2*N)+1)
    rw [shape,EvenModFourPath.seam (by omega : 0<2*s) (by omega : 0<2*N)]
    exact hcol
  have Q := out_colour D (x:=x) (e:=e) rfl hx hodd
  rw [hi] at Q
  exact .join (rev Q) (.join (row_step D (show ri e=ri f from rfl)) (col_step D hc))

#print axioms first_in
#print axioms first_out
#print axioms seam_in

end DensePrime.EvenModFourAnchorWalk
