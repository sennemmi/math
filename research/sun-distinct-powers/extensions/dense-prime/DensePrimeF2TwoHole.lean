import DensePrimeF2SmallHoles
import Mathlib.Logic.Equiv.Basic

/-! Complete two-hole theorem in elementary 2-groups of dimension d+2.
Two explicit coordinate clearings replace a basis-extension argument. -/
namespace DensePrime.F2TwoHole

open DensePrime.F2SmallHoles

private def first (d : Nat) : Fin (d+2) := ⟨0, by omega⟩
private def second (d : Nat) : Fin (d+2) := ⟨1, by omega⟩

private def basisAt {d : Nat} (i : Fin (d+2)) : Vec d :=
  fun j => if j = i then 1 else 0

private theorem two_zero (a : ZMod 2) : a+a=0 := by
  have ht : (2:ZMod 2) = 0 := by decide
  rw [← two_mul, ht, zero_mul]

private theorem one_of_ne_zero {z : ZMod 2} (hz : z ≠ 0) : z = 1 :=
  (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) z hz

private def clear {d : Nat} (i : Fin (d+2)) (a x : Vec d) : Vec d :=
  fun j => if j = i then x j else x j + x i * a j

private theorem clear_add {d : Nat} (i : Fin (d+2)) (a x y : Vec d) :
    clear i a (x+y) = clear i a x + clear i a y := by
  funext j
  by_cases hj : j = i
  · simp [clear,hj]
  · simp only [clear, hj, if_false, Pi.add_apply, add_mul]
    abel

private theorem clear_involutive {d : Nat} (i : Fin (d+2)) (a : Vec d) :
    Function.Involutive (clear i a) := by
  intro x
  funext j
  by_cases hj : j = i
  · simp [clear,hj]
  · change (if j=i then clear i a x j else
      clear i a x j + clear i a x i * a j) = x j
    simp [clear,hj,add_assoc,two_zero]

private def clearEquiv {d : Nat} (i : Fin (d+2)) (a : Vec d) : Vec d ≃ Vec d where
  toFun := clear i a
  invFun := clear i a
  left_inv := clear_involutive i a
  right_inv := clear_involutive i a

private theorem clear_zero {d : Nat} (i : Fin (d+2)) (a : Vec d) :
    clear i a 0 = 0 := by
  funext j
  by_cases hj : j = i <;> simp [clear,hj]

private theorem clear_basis {d : Nat} {i : Fin (d+2)} {a : Vec d} (hi : a i = 1) :
    clear i a a = basisAt i := by
  funext j
  by_cases hj : j = i
  · simp [clear,basisAt,hj,hi]
  · simp [clear,basisAt,hj,hi,two_zero]

private theorem clear_other_basis {d : Nat} {i j : Fin (d+2)} (a : Vec d)
    (h : i ≠ j) : clear j a (basisAt i) = basisAt i := by
  funext k
  by_cases hk : k = j
  · simp [clear,hk]
  · simp [clear,hk,basisAt,h.symm]

private theorem coordinate_pair {d : Nat} (a b : Vec d) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ e : Vec d ≃ Vec d, (∀ x y, e (x+y) = e x + e y) ∧
      e a = basisAt (first d) ∧ e b = basisAt (second d) := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, a i = 1 := by
    by_contra hn
    apply ha
    funext k
    change a k = 0
    exact not_not.mp (fun h => hn ⟨k,one_of_ne_zero h⟩)
  let S := clearEquiv i a
  let c : Vec d := S b
  obtain ⟨j,hji,hj⟩ : ∃ j, j ≠ i ∧ c j = 1 := by
    by_contra hn
    have hz (k) (hki : k ≠ i) : c k = 0 :=
      not_not.mp (fun h => hn ⟨k,hki,one_of_ne_zero h⟩)
    by_cases hci : c i = 0
    · have hc : c = 0 := by
        funext k
        change c k = 0
        by_cases hk : k = i
        · simpa [hk] using hci
        · exact hz k hk
      exact hb (S.injective (hc.trans (clear_zero i a).symm))
    · have hc : c = basisAt i := by
        funext k
        by_cases hk : k = i
        · simp [basisAt,hk,one_of_ne_zero hci]
        · simp [basisAt,hk,hz k hk]
      exact hab (S.injective ((clear_basis hi).trans hc.symm))
  let q := Equiv.swap (first d) i
  let j₀ := q.symm j
  have hq : q (first d) = i := by simp [q]
  have hj₀ : first d ≠ j₀ := by
    intro he
    have h := congrArg q he
    rw [hq, show q j₀ = j by simp [j₀]] at h
    exact hji h.symm
  have h01 : first d ≠ second d := by
    intro he
    have h := congrArg Fin.val he
    simp [first,second] at h
  let t := Equiv.swap (second d) j₀
  let p := t.trans q
  have hp₀ : p (first d) = i := by
    change q (t (first d)) = i
    rw [show t (first d) = first d from Equiv.swap_apply_of_ne_of_ne h01 hj₀]
    exact hq
  have hp₁ : p (second d) = j := by
    change q (t (second d)) = j
    simp [t,j₀]
  let P : Vec d ≃ Vec d :=
    { toFun := fun x k => x (p k)
      invFun := fun x k => x (p.symm k)
      left_inv := fun x => funext (fun k => by simp)
      right_inv := fun x => funext (fun k => by simp) }
  have hP (k : Fin (d+2)) : P (basisAt (p k)) = basisAt k := by
    funext l
    change (if p l = p k then (1 : ZMod 2) else 0) = if l = k then 1 else 0
    simp
  let U := clearEquiv j c
  let e := (S.trans U).trans P
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x y
    change P (clear j c (clear i a (x+y))) =
      P (clear j c (clear i a x)) + P (clear j c (clear i a y))
    rw [clear_add, clear_add] <;> rfl
  · change P (clear j c (clear i a a)) = basisAt (first d)
    rw [clear_basis hi, clear_other_basis c hji.symm, ← hp₀]
    exact hP _
  · change P (clear j c c) = basisAt (second d)
    rw [clear_basis hj, ← hp₁]
    exact hP _

private theorem T_first {d : Nat} : T (basisAt (first d)) = basisAt (second d) := by
  have h01 : first d ≠ second d := by
    intro he
    have h := congrArg Fin.val he
    simp [first,second] at h
  have hlast : Fin.last (d+1) ≠ first d := by
    intro he
    have h := congrArg Fin.val he
    change d+1=0 at h
    omega
  funext i
  by_cases h0 : i.val = 0
  · have he : i = first d := Fin.ext h0
    subst i
    change basisAt (first d) (Fin.last (d+1)) = basisAt (second d) (first d)
    simp [basisAt,hlast,h01]
  · by_cases h1 : i.val = 1
    · have he : i = second d := Fin.ext h1
      subst i
      change basisAt (first d) (first d) + basisAt (first d) (Fin.last (d+1)) =
        basisAt (second d) (second d)
      simp [basisAt,hlast]
    · simp only [T,h0,h1,if_false]
      change basisAt (first d) ⟨i.val-1,by omega⟩ = basisAt (second d) i
      have hp : (⟨i.val-1,by omega⟩ : Fin (d+2)) ≠ first d := by
        intro he
        have h := congrArg Fin.val he
        change i.val-1=0 at h
        omega
      have hq : i ≠ second d := fun he => h1 (congrArg Fin.val he)
      simp [basisAt,hp,hq]

/-- A mutually invertible linear template sends any nonzero difference to
a distinct nonzero difference. -/
theorem difference_template {d : Nat} (a b : Vec d) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ L : Vec d ≃ Vec d, L 0 = 0 ∧ L a = b ∧
      Function.Injective (fun x => x + L x) := by
  obtain ⟨e,emap,hea,heb⟩ := coordinate_pair a b ha hb hab
  let φ := Equiv.ofBijective (T (d:=d)) (both_bijective d).1
  let L := (e.trans φ).trans e.symm
  have aconj (x : Vec d) : e (L x) = T (e x) := by simp [L,φ]
  have e0 : e 0 = 0 := by
    have h : e 0 + 0 = e 0 + e 0 := by simpa only [add_zero] using emap 0 0
    exact (add_left_cancel h).symm
  refine ⟨L, ?_, ?_, ?_⟩
  · apply e.injective
    rw [aconj,e0]
    funext i
    unfold T
    split <;> simp
  · apply e.injective
    rw [aconj,hea,heb,T_first]
  · intro x y h
    apply e.injective
    apply colour_injective d
    simpa only [emap,aconj,colour] using congrArg e h

/-- Two arbitrary distinct row and column holes in dimension d+2. Their
differences must be different: this is the exact sum obstruction. -/
theorem twoHole {d : Nat} (a₀ a₁ b₀ b₁ : Vec d)
    (ha : a₁ ≠ a₀) (hb : b₁ ≠ b₀) (hs : a₁-a₀ ≠ b₁-b₀) :
    ∃ f : {x : Vec d // x ≠ a₀ ∧ x ≠ a₁} → {x : Vec d // x ≠ b₀ ∧ x ≠ b₁},
      Function.Bijective f ∧ Function.Injective (fun x => x.val + (f x).val) := by
  obtain ⟨L,Lzero,Ldiff,Lrain⟩ :=
    difference_template (a₁-a₀) (b₁-b₀) (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb) hs
  let g : Vec d → Vec d := fun x => b₀ + L (x-a₀)
  have g0 : g a₀ = b₀ := by simp [g,Lzero]
  have g1 : g a₁ = b₁ := by rw [show g a₁ = b₀+L (a₁-a₀) from rfl,Ldiff]; abel
  have gi : Function.Injective g := by
    intro x y he
    have h : x-a₀ = y-a₀ := L.injective (add_left_cancel he)
    simpa using congrArg (fun z => z+a₀) h
  let f : {x : Vec d // x ≠ a₀ ∧ x ≠ a₁} → {x : Vec d // x ≠ b₀ ∧ x ≠ b₁} :=
    fun x => ⟨g x.val, ⟨fun e => x.property.1 (gi (e.trans g0.symm)),
      fun e => x.property.2 (gi (e.trans g1.symm))⟩⟩
  refine ⟨f,⟨?_,?_⟩,?_⟩
  · intro x y h
    exact Subtype.ext (gi (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx⟩ := Finite.surjective_of_injective gi y.val
    have h₀ : x ≠ a₀ := fun h => y.property.1 (hx.symm.trans (h ▸ g0))
    have h₁ : x ≠ a₁ := fun h => y.property.2 (hx.symm.trans (h ▸ g1))
    exact ⟨⟨x,⟨h₀,h₁⟩⟩,Subtype.ext hx⟩
  · intro x y he
    have claim (v : Vec d) : v+g v = (v-a₀)+L (v-a₀)+(a₀+b₀) := by dsimp [g]; abel
    change x.val+g x.val = y.val+g y.val at he
    rw [claim,claim] at he
    have hxy := Lrain (add_right_cancel he)
    exact Subtype.ext (by simpa using congrArg (fun z => z+a₀) hxy)

#print axioms difference_template
#print axioms twoHole

end DensePrime.F2TwoHole

