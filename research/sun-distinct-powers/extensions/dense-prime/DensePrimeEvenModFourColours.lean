import DensePrimeEvenModFourCoordinate
import DensePrimeEvenModFourRotation

/-! Complete colour inventory of the rotated two-block board.
The colour indices are two copies of each residue modulo a+n. The
first layer supplies the two odd exceptions and the second layer
supplies the one even seam. Only the two actual midpoint holes remain. -/
namespace DensePrime.EvenModFourColours

open DensePrime.EvenSameColourPairs

abbrev H (a n : Nat) := 2*(a+n)
abbrev U (a n : Nat) := 2*(a+n)-a

structure Data (a n r : Nat) : Prop where
  ha : 2≤a
  hn : 2≤n
  ae : a%2=0
  hr : r<H a n
  outside : r<a ∨ U a n+1<r
  distinct : r%(a+n)≠a

def col (a n : Nat) (e : Bool × Nat) : Nat :=
  if e.1 then EvenModFourPath.next a n e.2
  else EvenModFourRotation.rotate a (U a n) e.2

def live (a n r : Nat) (e : Bool × Nat) : Prop :=
  e.2<H a n ∧ if e.1 then e.2≠0 else e.2≠r

def label (a n : Nat) (e : Bool × Nat) : Nat := (e.2+col a n e)%(H a n)

def coordInv (a n u : Nat) : Nat :=
  if u<2*a then H a n-2-u else u-2*a

theorem coord_inv {a n u : Nat} (ha : 0<a) (hn : 0<n)
    (hu : u<H a n-1) (hz : u≠2*a-1) :
    OddEdge (a+n) n (coordInv a n u) ∧ coordinate (a+n) n (coordInv a n u)=u := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  by_cases hh : u<2*a
  · have h₀ : coordInv a n u=2*(a+n)-2-u := by simp [coordInv,hh]
    refine ⟨⟨by rw [h₀]; omega,by rw [h₀]; omega⟩,?_⟩
    rw [h₀,coordinate,if_neg (by omega)]
    omega
  · have h₀ : coordInv a n u=u-2*a := by simp [coordInv,hh]
    refine ⟨⟨by rw [h₀]; omega,by rw [h₀]; omega⟩,?_⟩
    rw [h₀,coordinate,if_pos (by omega)]
    omega

private theorem path_inj {a n i j : Nat} (ha : 0<a) (hn : 0<n)
    (hi : i<H a n) (hj : j<H a n)
    (he : EvenModFourCoordinate.V a n i=EvenModFourCoordinate.V a n j) : i=j := by
  have bij := SameParityPath.path_bijective (b:=1) ha (by omega : a<a+n)
  have he' : SameParityPath.path (a+n) a 1 (by omega) ⟨i,hi⟩ =
      SameParityPath.path (a+n) a 1 (by omega) ⟨j,hj⟩ := Fin.ext he
  exact congrArg Fin.val (bij.1 he')

private theorem path_surj {a n x : Nat} (ha : 0<a) (hn : 0<n) (hx : x<H a n) :
    ∃ i, i<H a n ∧ EvenModFourCoordinate.V a n i=x := by
  obtain ⟨i,hi⟩ := (SameParityPath.path_bijective (b:=1) ha
    (by omega : a<a+n)).2 ⟨x,hx⟩
  exact ⟨i.val,i.isLt,congrArg Fin.val hi⟩

private theorem path_live {a n i : Nat} (ha : 0<a) (hn : 0<n) (hi : i<H a n-1) :
    EvenModFourCoordinate.V a n i<H a n ∧ EvenModFourCoordinate.V a n i≠0 := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  exact ⟨SameParityPath.vertex_lt (by omega) (by omega),fun e => by
    have hlast := (SameParityPath.endpoints (b:=1) ha (by omega : a<a+n)).2
    have ee := path_inj ha hn (by omega : i<H a n) (by omega : H a n-1<H a n)
      (e.trans hlast.symm)
    omega⟩

private theorem shift_mod (u m : Nat) : (u+m)%m = u%m := by
  rw [Nat.add_mod u m m,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

private theorem seam_arithmetic {a n : Nat} (hn : 2≤n) :
    (2*n+1+1)%H a n=(2*(U a n+1))%H a n := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  have e : 2*(U a n+1)=2*n+2+H a n := by omega
  rw [e,shift_mod]

private theorem rotation_parameters {a n r : Nat} (D : Data a n r) :
    a+2≤U a n ∧ U a n%2=a%2 ∧ U a n+1<H a n := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  obtain ⟨ha,hn,he,_,_,_⟩ := D
  omega

/-- Ordered odd slots before reduction. The two replacements are
actual first-layer rows; every other slot is an actual path edge. -/
def oddSource (a n u : Nat) : Bool × Nat :=
    if u=2*a-1 then (false,a+1)
    else if u=H a n-1 then (false,U a n)
    else (true,EvenModFourCoordinate.V a n (coordInv a n u))

def evenSource (a n u : Nat) : Bool × Nat :=
    if u=U a n+1 then (true,2*n+1)
    else (false,EvenModFourRotation.unmidpoint a (U a n) u)

theorem odd_label {a n r u : Nat} (D : Data a n r) (hu : u<H a n) :
    live a n r (oddSource a n u) ∧
      label a n (oddSource a n u) = 2*((u+(n+1))%(a+n))+1 := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  have ha := D.ha
  have hn := D.hn
  have houtside := D.outside
  unfold oddSource
  by_cases h₀ : u=2*a-1
  · rw [if_pos h₀]
    constructor
    · change a+1<H a n ∧ a+1≠r
      constructor <;> omega
    · change ((a+1)+EvenModFourRotation.rotate a (U a n) (a+1))%H a n=_
      have hU : a+1≠U a n := by omega
      rw [EvenModFourRotation.rotate,if_neg hU,if_pos rfl,h₀,show 2*a-1+(n+1)=a+(a+n) by omega]
      rw [shift_mod,
        Nat.mod_eq_of_lt (by omega : a<a+n),Nat.mod_eq_of_lt (by omega : a+1+a<H a n)]
      omega
  rw [if_neg h₀]
  by_cases h₁ : u=H a n-1
  · rw [if_pos h₁]
    constructor
    · change U a n<H a n ∧ U a n≠r
      constructor <;> omega
    · change (U a n+EvenModFourRotation.rotate a (U a n) (U a n))%H a n=_
      rw [EvenModFourRotation.rotate,if_pos rfl,h₁]
      have hA : U a n+(U a n+1)=(2*n+1)+H a n := by omega
      have hB : H a n-1+(n+1)=n+H a n := by omega
      rw [hA,hB,shift_mod (2*n+1) (H a n)]
      change (2*n+1)%H a n=2*((n+2*(a+n))%(a+n))+1
      have hC : n+2*(a+n)=(n+(a+n))+(a+n) := by omega
      rw [hC,shift_mod (n+(a+n)),shift_mod n,
        Nat.mod_eq_of_lt (by omega : n<a+n),Nat.mod_eq_of_lt (by omega : 2*n+1<H a n)]
  · rw [if_neg h₁]
    obtain ⟨hi,hh⟩ := coord_inv (by omega : 0<a) (by omega : 0<n) (by omega) h₀
    exact ⟨path_live (by omega) (by omega) hi.1,by
      change (EvenModFourCoordinate.V a n (coordInv a n u)+EvenModFourPath.next a n (EvenModFourCoordinate.V a n (coordInv a n u)))%(2*(a+n)) = _
      rw [EvenModFourCoordinate.odd_colour_coordinate (by omega : 0<a)
        (by omega : 0<n) (by have := hi.1; omega) hi.2,hh]⟩

theorem even_label {a n r u : Nat} (D : Data a n r) (hu : u<H a n)
    (hr : u≠r) (ha : u≠a) :
    live a n r (evenSource a n u) ∧ label a n (evenSource a n u)=(2*u)%H a n := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  obtain ⟨hs,hp,hU⟩ := rotation_parameters D
  unfold evenSource
  by_cases h : u=U a n+1
  · rw [if_pos h]
    have ha := D.ha
    have hn := D.hn
    refine ⟨?_,?_⟩
    · change 2*n+1<H a n ∧ 2*n+1≠0
      constructor <;> omega
    change (2*n+1+EvenModFourPath.next a n (2*n+1))%H a n=_
    rw [EvenModFourPath.seam (by omega : 0<a) (by omega : 0<n),h]
    exact seam_arithmetic hn
  · rw [if_neg h]
    let x := EvenModFourRotation.unmidpoint a (U a n) u
    obtain ⟨hx,hxU,hxA⟩ := EvenModFourRotation.unmidpoint_range hs hp hU hu ha h
    have hinv := EvenModFourRotation.unmidpoint_inverse hs hp ha h
    have hrx : x≠r := by
      intro e
      have HE : ¬ EvenModFourRotation.evenChain a (U a n) r := by
        unfold EvenModFourRotation.evenChain
        have := D.outside
        omega
      have HO : ¬ EvenModFourRotation.oddChain a (U a n) r := by
        unfold EvenModFourRotation.oddChain
        have := D.outside
        omega
      have er := congrArg (EvenModFourRotation.midpoint a (U a n)) e
      rw [show EvenModFourRotation.midpoint a (U a n) x=u from hinv] at er
      exact hr (er.trans (by simp [EvenModFourRotation.midpoint,HE,HO]))
    refine ⟨⟨hx,hrx⟩,?_⟩
    change (x+EvenModFourRotation.rotate a (U a n) x)%H a n=_
    rw [EvenModFourRotation.midpoint_formula hxU hxA,hinv]

/-- Colour fibres can be exhausted by the two coordinate lists. -/
theorem source_complete {a n r : Nat} (D : Data a n r) {e : Bool × Nat}
    (he : live a n r e) :
    (∃ u, u<H a n ∧ oddSource a n u=e) ∨
    (∃ u, u<H a n ∧ u≠r ∧ u≠a ∧ evenSource a n u=e) := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  have ha := D.ha
  have hn := D.hn
  have hr := D.hr
  obtain ⟨hs,hp,hU⟩ := rotation_parameters D
  obtain ⟨b,x⟩ := e
  cases b
  · have hx : x<H a n := he.1
    have hxR : x≠r := he.2
    by_cases hxA : x=a+1
    · exact Or.inl ⟨2*a-1,by omega,by simp [oddSource,hxA]⟩
    by_cases hxU : x=U a n
    · exact Or.inl ⟨H a n-1,by omega,by simp [oddSource,hxU,show H a n-1≠2*a-1 by omega]⟩
    let u := EvenModFourRotation.midpoint a (U a n) x
    obtain ⟨hu,hua,huU⟩ := EvenModFourRotation.midpoint_range hs hp hU hx hxU hxA
    have eR := (EvenModFourRotation.exact_midpoints hs hp hU D.outside u).mpr
      ⟨x,hx,hxR,hxU,hxA,rfl⟩
    exact Or.inr ⟨u,hu,eR.2.1,hua,by
      simp only [evenSource,if_neg (show u≠U a n+1 from huU),u,
        EvenModFourRotation.midpoint_inverse hs hp hxU hxA]⟩
  · have hx : x<H a n := he.1
    have hxZ : x≠0 := he.2
    by_cases hxN : x=2*n+1
    · have hrU : U a n+1≠r := by have := D.outside; omega
      exact Or.inr ⟨U a n+1,hU,hrU,by omega,by simp [evenSource,hxN]⟩
    obtain ⟨i,hi,hiX⟩ := path_surj (by omega : 0<a) (by omega : 0<n) hx
    have hiL : i<H a n-1 := by
      by_contra! h
      have eq : i=H a n-1 := by omega
      change SameParityPath.vertex (a+n) a 1 i=x at hiX
      rw [eq,(SameParityPath.endpoints (b:=1) (by omega : 0<a)
        (by omega : a<a+n)).2] at hiX
      exact hxZ hiX.symm
    have hiS : i≠2*n-1 := by
      intro eq
      have hl : i+1<H a n := by omega
      have Q := EvenModFourCoordinate.next_at (by omega : 0<a) (by omega : 0<n) hl
      have hprev : EvenModFourPath.prev a n 1=2*n+1 := by
        have hh := EvenModFourPath.prev_next (by omega : 0<a) (by omega : 0<n)
          (by omega : 2*n+1<H a n)
        rwa [EvenModFourPath.seam (by omega : 0<a) (by omega : 0<n)] at hh
      have hf : EvenModFourCoordinate.V a n (2*n)=1 := by
        unfold EvenModFourCoordinate.V SameParityPath.vertex
        rw [show a+n-a=n by omega,if_neg (Nat.lt_irrefl _)]
        simp [show 1+(a+n)-1=a+n by omega]
      rw [hiX,eq,show 2*n-1+1=2*n by omega,hf] at Q
      have hh := congrArg (EvenModFourPath.prev a n) Q
      rw [EvenModFourPath.prev_next (by omega : 0<a) (by omega : 0<n) hx,hprev] at hh
      exact hxN hh
    let u := coordinate (a+n) n i
    obtain ⟨hu,huA⟩ := coordinate_range (by omega : 0<n) (by omega : n<a+n) ⟨hiL,hiS⟩
    have hhA : u≠2*a-1 := by simpa [u,show a+n-n=a by omega] using huA
    have hhU : u≠H a n-1 := by change u<H a n-1 at hu; omega
    obtain ⟨j,hj⟩ := coord_inv (by omega : 0<a) (by omega : 0<n) hu hhA
    have HH := coordinate_inj (by omega : 0<n) (by omega : n<a+n) j ⟨hiL,hiS⟩ hj
    have hiEq : coordInv a n u=i := HH
    exact Or.inl ⟨u,by omega,by rw [oddSource,if_neg hhA,if_neg hhU,hiEq,hiX]⟩

private theorem strip {m x : Nat} (hx : x<2*m) :
    x%m=if x<m then x else x-m := by
  by_cases e : x<m
  · rw [if_pos e,Nat.mod_eq_of_lt e]
  · rw [if_neg e]
    have h : x=(x-m)+m := by omega
    conv => lhs; rw [h]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

private theorem tag_even {m x : Nat} (hx : x<2*m) :
    (2*x)%(2*m)=2*(if x<m then x else x-m) := by
  rw [strip (by omega : 2*x<2*(2*m))]
  split_ifs <;> omega

theorem even_fibre {a n r k : Nat} (D : Data a n r) (hk : k<a+n)
    {e : Bool × Nat} (E : live a n r e) :
    label a n e=2*k ↔
    (k≠r ∧ k≠a ∧ e=evenSource a n k) ∨
    (k+(a+n)≠r ∧ e=evenSource a n (k+(a+n))) := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  have hapos := D.ha
  have hnpos := D.hn
  constructor
  · intro Hc
    rcases source_complete D E with ⟨u,hu,rfl⟩|⟨u,hu,ur,ua,rfl⟩
    · rw [(odd_label D hu).2] at Hc
      omega
    · rw [(even_label D hu ur ua).2,tag_even hu] at Hc
      split_ifs at Hc with hh
      · have e : u=k := by omega
        subst u
        exact Or.inl ⟨ur,ua,rfl⟩
      · have e : u=k+(a+n) := by omega
        subst u
        exact Or.inr ⟨ur,rfl⟩
  · rintro (⟨hr,ha,rfl⟩|⟨hr,rfl⟩)
    · rw [(even_label D (by omega) hr ha).2,tag_even (by omega : k<H a n),if_pos hk]
    · have hu : k+(a+n)<H a n := by omega
      have hn := D.hn
      rw [(even_label D hu hr (by omega)).2,tag_even hu,if_neg (by omega : ¬ k+(a+n)<a+n)]
      omega

theorem oddSource_inj {a n u v : Nat} (ha : 0<a) (hn : 0<n)
    (hu : u<H a n) (hv : v<H a n) (he : oddSource a n u=oddSource a n v) : u=v := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  unfold oddSource at he
  split_ifs at he with p q p' q' <;> simp at he <;> try omega
  have hu' : u<H a n-1 := by omega
  have hv' : v<H a n-1 := by omega
  have huA : u≠2*a-1 := by assumption
  have hvA : v≠2*a-1 := by assumption
  obtain ⟨hi,ei⟩ := coord_inv ha hn hu' huA
  obtain ⟨hj,ej⟩ := coord_inv ha hn hv' hvA
  have h := path_inj ha hn (by have := hi.1; omega : coordInv a n u<H a n)
    (by have := hj.1; omega : coordInv a n v<H a n) he
  rw [h,ej] at ei
  exact ei.symm

theorem evenSource_inj {a n r u v : Nat} (D : Data a n r)
    (ua : u≠a) (va : v≠a) (he : evenSource a n u=evenSource a n v) : u=v := by
  obtain ⟨hs,hp,_⟩ := rotation_parameters D
  unfold evenSource at he
  split_ifs at he with p q <;> simp at he <;> try omega
  have up : u≠U a n+1 := by assumption
  have vp : v≠U a n+1 := by assumption
  have eh := congrArg (EvenModFourRotation.midpoint a (U a n)) he
  rwa [EvenModFourRotation.unmidpoint_inverse hs hp ua up,
    EvenModFourRotation.unmidpoint_inverse hs hp va vp] at eh

def oddIndex (a n k : Nat) : Nat := (k+(a-1))%(a+n)

theorem oddIndex_tag {a n k : Nat} (ha : 0<a) (hk : k<a+n) :
    (oddIndex a n k+(n+1))%(a+n)=k := by
  have e : Nat.ModEq (a+n) (oddIndex a n k) (k+(a-1)) := by
    change ((k+(a-1))%(a+n))%(a+n) = _
    exact Nat.mod_mod _ _
  have E := e.add_right (n+1)
  change (oddIndex a n k+(n+1))%(a+n)=(k+(a-1)+(n+1))%(a+n) at E
  rw [show k+(a-1)+(n+1)=k+(a+n) by omega,shift_mod k (a+n),Nat.mod_eq_of_lt hk] at E
  exact E

theorem odd_fibre {a n r k : Nat} (D : Data a n r) (hk : k<a+n)
    {e : Bool × Nat} (E : live a n r e) :
    label a n e=2*k+1 ↔
      e=oddSource a n (oddIndex a n k) ∨ e=oddSource a n (oddIndex a n k+(a+n)) := by
  have hHeight : H a n=2*(a+n) := rfl
  have hTop : U a n=2*(a+n)-a := rfl
  have ha := D.ha
  have hn := D.hn
  let u₀ := oddIndex a n k
  have hlt : u₀<a+n := Nat.mod_lt _ (by omega)
  have htag : (u₀+(n+1))%(a+n)=k := oddIndex_tag (by omega) hk
  constructor
  · intro Hc
    rcases source_complete D E with ⟨u,hu,rfl⟩|⟨u,hu,ur,ua,rfl⟩
    · rw [(odd_label D hu).2] at Hc
      have e : Nat.ModEq (a+n) (u+(n+1)) (u₀+(n+1)) := by
        change (u+(n+1))%(a+n)=(u₀+(n+1))%(a+n)
        rw [htag]
        omega
      have eh := Nat.ModEq.add_right_cancel' (n+1) e
      change u%(a+n)=u₀%(a+n) at eh
      rw [strip hu,Nat.mod_eq_of_lt hlt] at eh
      split_ifs at eh <;> first
        | exact Or.inl (congrArg (oddSource a n) (by omega : u=u₀))
        | exact Or.inr (congrArg (oddSource a n) (by omega : u=u₀+(a+n)))
    · rw [(even_label D hu ur ua).2,tag_even hu] at Hc
      omega
  · rintro (rfl | rfl)
    · rw [(odd_label D (by omega : u₀<H a n)).2,htag]
    · rw [(odd_label D (by omega : u₀+(a+n)<H a n)).2,
        show u₀+(a+n)+(n+1)=(u₀+(n+1))+(a+n) by omega,
        shift_mod (u₀+(n+1)) (a+n),htag]

/-- Projection of an integer odd colour computed using the label in the
contracted ladder. -/
theorem odd_tag {m x : Nat} (hx : x<2*(2*m)) (hodd : x%2=1) :
    x%(2*m)=2*((x/2)%m)+1 := by
  have hh : x/2<2*m := by omega
  rw [strip hx,strip hh]
  split_ifs <;> omega

#print axioms coord_inv
#print axioms odd_label
#print axioms even_label
#print axioms source_complete
#print axioms even_fibre
#print axioms oddSource_inj
#print axioms evenSource_inj
#print axioms odd_fibre
#print axioms odd_tag

end DensePrime.EvenModFourColours
