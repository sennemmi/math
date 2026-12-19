import DensePrimeSameParityPath
import DensePrimeEvenModFourPath
import DensePrimeEvenSameColourPairs

/-! Match the partial-permutation arrows to the actual two-block path
coordinates. This permits exact odd-colour counts on the latter and
exact incidence edge witnesses on the former. -/
namespace DensePrime.EvenModFourCoordinate

open DensePrime.EvenSameColourPairs

def V (a n i : Nat) : Nat := DensePrime.SameParityPath.vertex (a+n) a 1 i

private theorem left_even {a n i : Nat} (ha : 0<a) (hn : 0<n)
    (hi : i+1<2*n) (hp : i%2=0) :
    V a n i=2*(a+i/2) ∧ V a n (i+1)=2*(1+i/2)+1 := by
  have hsub : a+n-a=n := by omega
  have hI : i<2*n := by omega
  have hP : (i+1)%2≠0 := by omega
  have hdiv : (i+1)/2=i/2 := by omega
  simp only [V,DensePrime.SameParityPath.vertex,hsub,if_pos hI,if_pos hi,if_pos hp,if_neg hP,hdiv,
    Nat.mod_eq_of_lt (by omega : 1+i/2<a+n)] <;> simp

private theorem left_odd {a n i : Nat} (ha : 0<a) (hn : 0<n)
    (hi : i+1<2*n) (hp : i%2≠0) :
    V a n i=2*(1+i/2)+1 ∧ V a n (i+1)=2*(a+i/2+1) := by
  have hsub : a+n-a=n := by omega
  have hI : i<2*n := by omega
  have hP : (i+1)%2=0 := by omega
  have hdiv : (i+1)/2=i/2+1 := by omega
  simp only [V,DensePrime.SameParityPath.vertex,hsub,if_pos hI,if_pos hi,if_neg hp,if_pos hP,hdiv,
    Nat.mod_eq_of_lt (by omega : 1+i/2<a+n)]
  constructor <;> first | trivial | omega

private theorem seam {a n : Nat} (ha : 0<a) (hn : 0<n) :
    V a n (2*n-1)=2*n+1 ∧ V a n (2*n)=1 := by
  have hsub : a+n-a=n := by omega
  have hI : 2*n-1<2*n := by omega
  have hp : (2*n-1)%2≠0 := by omega
  have hd : (2*n-1)/2=n-1 := by omega
  have hp' : (2*n-2*n)%2=0 := by simp
  have hd' : (2*n-2*n)/2=0 := by simp
  simp only [V,DensePrime.SameParityPath.vertex,hsub,if_pos hI,if_neg (Nat.lt_irrefl _),
    if_neg hp,if_pos hp',hd,hd',Nat.sub_zero]
  simp [show 1+(a+n)-1=a+n by omega,show 1+(n-1)=n by omega,
    Nat.mod_eq_of_lt (by omega : n<a+n)]

private theorem interior_right_even {a n j : Nat} (ha : 0<a) (hn : 0<n)
    (hj : j+1<2*a) (hp : j%2=0) :
    V a n (2*n+j)=2*(((a+n)-j/2)%(a+n))+1 ∧
    V a n (2*n+j+1)=2*(a-1-j/2) := by
  have hsub : a+n-a=n := by omega
  have hI : ¬ 2*n+j<2*n := by omega
  have hJ : ¬ 2*n+j+1<2*n := by omega
  have hN : 2*n+j-2*n=j := by omega
  have hM : 2*n+j+1-2*n=j+1 := by omega
  have hP : (j+1)%2≠0 := by omega
  have hdiv : (j+1)/2=j/2 := by omega
  simp only [V,DensePrime.SameParityPath.vertex,hsub,if_neg hI,if_neg hJ,hN,hM,
    if_pos hp,if_neg hP,hdiv,show 1+(a+n)-1=a+n by omega] <;> simp

private theorem interior_right_odd {a n j : Nat} (ha : 0<a) (hn : 0<n)
    (hj : j+1<2*a) (hp : j%2≠0) :
    V a n (2*n+j)=2*(a-1-j/2) ∧
    V a n (2*n+j+1)=2*(a+n-(j/2+1))+1 := by
  have hsub : a+n-a=n := by omega
  have hI : ¬ 2*n+j<2*n := by omega
  have hJ : ¬ 2*n+j+1<2*n := by omega
  have hN : 2*n+j-2*n=j := by omega
  have hM : 2*n+j+1-2*n=j+1 := by omega
  have hP : (j+1)%2=0 := by omega
  have hdiv : (j+1)/2=j/2+1 := by omega
  simp only [V,DensePrime.SameParityPath.vertex,hsub,if_neg hI,if_neg hJ,hN,hM,
    if_neg hp,if_pos hP,hdiv,show 1+(a+n)-1=a+n by omega,
    Nat.mod_eq_of_lt (by omega : a+n-(j/2+1)<a+n)] <;> simp

/-- Every nonterminal step of the two-block path agrees with the
explicit projected permutation arrow. -/
theorem next_at {a n i : Nat} (ha : 0<a) (hn : 0<n) (hi : i+1<2*(a+n)) :
    DensePrime.EvenModFourPath.next a n (V a n i)=V a n (i+1) := by
  by_cases hleft : i+1<2*n
  · by_cases he : i%2=0
    · obtain ⟨hI,hJ⟩ := left_even ha hn hleft he
      rw [hI,hJ]
      unfold DensePrime.EvenModFourPath.next
      dsimp only
      have h₁ : 2*(a+i/2)≠0 := by omega
      have h₂ : (2*(a+i/2))%2=0 := by omega
      have h₃ : (2*(a+i/2))/2=a+i/2 := by omega
      rw [if_neg h₁,if_pos h₂,h₃,if_pos (by omega : a≤a+i/2)]
      omega
    · obtain ⟨hI,hJ⟩ := left_odd ha hn hleft he
      rw [hI,hJ]
      unfold DensePrime.EvenModFourPath.next
      dsimp only
      have h₁ : 2*(1+i/2)+1≠0 := by omega
      have h₂ : (2*(1+i/2)+1)%2≠0 := by omega
      have h₃ : (2*(1+i/2)+1)/2=1+i/2 := by omega
      rw [if_neg h₁,if_neg h₂,h₃,if_neg (by omega : 1+i/2≠0),if_pos (by omega : 1+i/2<n)]
      omega
  by_cases hseam : i=2*n-1
  · obtain ⟨hI,hJ⟩ := seam ha hn
    rw [hseam, hI,show 2*n-1+1=2*n by omega,hJ,DensePrime.EvenModFourPath.seam ha hn]
  · let j := i-2*n
    have hj : j+1<2*a := by dsimp [j]; omega
    have hidx : i=2*n+j := by dsimp [j]; omega
    by_cases hp : j%2=0
    · obtain ⟨hI,hJ⟩ := interior_right_even ha hn hj hp
      rw [hidx,hI,hJ]
      by_cases hj0 : j/2=0
      · rw [hj0,Nat.sub_zero,Nat.mod_self,Nat.mul_zero,zero_add]
        simp [DensePrime.EvenModFourPath.next]
      · have hlt : a+n-j/2<a+n := by omega
        rw [Nat.mod_eq_of_lt hlt]
        unfold DensePrime.EvenModFourPath.next
        dsimp only
        have h₁ : 2*(a+n-j/2)+1≠0 := by omega
        have h₂ : (2*(a+n-j/2)+1)%2≠0 := by omega
        have h₃ : (2*(a+n-j/2)+1)/2=a+n-j/2 := by omega
        rw [if_neg h₁,if_neg h₂,h₃,if_neg (by omega : a+n-j/2≠0),
          if_neg (by omega : ¬a+n-j/2<n),if_neg (by omega : a+n-j/2≠n)]
        omega
    · obtain ⟨hI,hJ⟩ := interior_right_odd ha hn hj hp
      rw [hidx,hI,hJ]
      unfold DensePrime.EvenModFourPath.next
      dsimp only
      have h₁ : 2*(a-1-j/2)≠0 := by omega
      have h₂ : (2*(a-1-j/2))%2=0 := by omega
      have h₃ : (2*(a-1-j/2))/2=a-1-j/2 := by omega
      rw [if_neg h₁,if_pos h₂,h₃,if_neg (by omega : ¬a≤a-1-j/2)]
      omega

/-- Each odd label comes from exactly the single interval coordinate
used in the two-block proof, apart from the missing seam. -/
theorem odd_colour_coordinate {a n i : Nat} (ha : 0<a) (hn : 0<n)
    (hi : i+1<2*(a+n)) (his : i≠2*n-1) :
    (V a n i+DensePrime.EvenModFourPath.next a n (V a n i))%(2*(a+n)) =
      2*((coordinate (a+n) n i+(n+1))%(a+n))+1 := by
  rw [next_at ha hn hi]
  have shift (u m : Nat) : (u+m)%m=u%m := by
    rw [Nat.add_mod u m m,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  have hsub : a+n-a=n := by omega
  by_cases hh : i+1<2*n
  · simp only [V]
    rw [DensePrime.SameParityPath.first_block_colours (m:=a+n) (a:=a) (b:=1) (j:=i) (by omega)
      (by simpa only [hsub] using hh),coordinate,if_pos (by omega : i<2*n-1)]
    apply congrArg (fun j : Nat => 2*j+1)
    have H : 2*(a+n-n)+i+(n+1)=(a+1+i)+(a+n) := by omega
    rw [H,shift]
  · let j := i-2*n
    have hj : j+1<2*a := by dsimp [j]; omega
    have hI : i=2*n+j := by dsimp [j]; omega
    have H : (V a n i+V a n (i+1))%(2*(a+n))=2*((a+1+2*(a+n)-2-j)%(a+n))+1 := by
      rw [hI]
      have h := DensePrime.SameParityPath.second_block_colours (m:=a+n) (a:=a) (b:=1)
        (i:=j) ha (by omega) hj
      simpa only [V,hsub] using h
    rw [H,coordinate,if_neg (by omega : ¬i<2*n-1)]
    apply congrArg (fun j : Nat => 2*j+1)
    have hE : a+1+2*(a+n)-2-j=(2*(a+n)-2-i+(n+1))+(a+n) := by omega
    rw [hE,shift]

#print axioms next_at
#print axioms odd_colour_coordinate

end DensePrime.EvenModFourCoordinate
