import GaleSnevily
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.ZMod

/-! Finite-support version of the quota test.  Only row labels occurring on A
and B are numbered, not every row in a potentially infinite ambient group.
In particular the intrinsic quotient G/2G need not be finite. -/
namespace Sun34.Quota
open Finset Dominance Pairs
open scoped Classical
noncomputable section
variable {I G Q:Type*} [Fintype I] [AddCommGroup G] [AddCommGroup Q] {k:ℕ}

private def mark (u:Fin k) : Fin k → ZMod 2 := fun v => if u=v then 1 else 0

private theorem mark_inj : Function.Injective (mark (k:=k)) := by
  intro u v eq
  by_contra ne
  have ev := congrFun eq u
  simp [mark,Ne.symm ne] at ev

/-- A finite-support dominance test. A collision in the forward direction
forces equality of row labels; within each row the odd-part coordinates
distinguish labels.  The counts of B dominate the counts of A. -/
theorem supportedDirection (hS:OddPart.FiniteOddSnevily)
    (P : G →+ Q) (hq : ∀ z:Q, z+z=0 → z=0)
    (a b:I→G) (r s:I→Fin k)
    (ia:Function.Injective (fun i=>(r i,P (a i))))
    (ib:Function.Injective (fun i=>(s i,P (b i))))
    (rowInv : ∀ i j u v, a i+(b u+b u)=a j+(b v+b v) → r i=r j)
    (mon:Antitone (sums r)) (dom:Dom (sums s) (sums r)) : Matches a b false := by
  classical
  let q := fun i=>P (b i)
  have simple : Simple s q := ib
  obtain ⟨t,hs,eq⟩ := realizes q s (sums r) mon simple dom ((sum_sums r).trans (sum_sums s).symm)
  let f (v:Fin k) : Fib r v ≃ Fib t v := ((enum r v).symm.trans
    (finCongr (show cap r v = cap t v by rw [cap_row,cap_row,eq]))).trans (enum t v)
  let π : Equiv.Perm I := Equiv.ofFiberEquiv f
  have lab (i:I) : t (π i)=r i := (f (r i) ⟨i,rfl⟩).property
  let U : I→(Fin k→ZMod 2)×Q := fun i=>(mark (r i),P (a i))
  let V : I→(Fin k→ZMod 2)×Q := fun i=>(0,P (b i))
  have ui : Function.Injective U := by
    intro i j h
    have h₁ : mark (r i) = mark (r j) := congrArg Prod.fst h
    have h₂ : P (a i) = P (a j) := congrArg Prod.snd h
    exact ia (Prod.ext (mark_inj h₁) h₂)
  have hv : ∀ e:Fin k→ZMod 2,e+e=0 := by
    intro e; funext v; exact (by decide : ∀ x:ZMod 2,x+x=0) (e v)
  obtain ⟨σ,hσ⟩ := fromAssignment hS hv hq U V ui π (by
    intro i j h₁ h₂
    apply π.injective; apply hs
    exact Prod.ext ((lab i).trans ((mark_inj h₁).trans (lab j).symm)) h₂)
  refine ⟨σ,?_⟩
  intro i j h
  apply hσ
  apply Prod.ext
  · change mark (r i)+(0+0)=mark (r j)+(0+0)
    rw [rowInv i j (σ i) (σ j) h]
  · change P (a i)+(P (b (σ i))+P (b (σ i)))=P (a j)+(P (b (σ j))+P (b (σ j)))
    change a i + (b (σ i) + b (σ i)) = a j + (b (σ j) + b (σ j)) at h
    simpa only [map_add] using congrArg P h

/-- Canonical row map for an arbitrary group without order-four elements:
the fibers are cosets of 2G; labels need only classify the finite input. -/
def doubleMap : G →+ G := AddMonoidHom.id G + AddMonoidHom.id G
def rowMap : G →+ G ⧸ (doubleMap (G:=G)).range := QuotientAddGroup.mk' _

theorem intrinsicDirection (hS:OddPart.FiniteOddSnevily)
    (noFour : ∀ x:G,(x+x)+(x+x)=0 → x+x=0)
    (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b) (r s:I→Fin k)
    (ra:∀ i j, r i=r j ↔ rowMap (a i)=rowMap (a j))
    (rb:∀ i j, s i=s j ↔ rowMap (b i)=rowMap (b j))
    (mon:Antitone (sums r)) (dom:Dom (sums s) (sums r)) : Matches a b false := by
  classical
  let D := (doubleMap (G:=G)).range
  let P : G →+ D := (doubleMap (G:=G)).rangeRestrict
  have hq : ∀ z:D,z+z=0 → z=0 := by
    rintro ⟨z,x,rfl⟩ hh; apply Subtype.ext; apply noFour
    exact congrArg Subtype.val hh
  have both {x y:G} (h:rowMap x=rowMap y) (e:P x=P y) : x=y := by
    have qz:rowMap (x-y)=0 := by rw [map_sub,h,sub_self]
    obtain ⟨z,hz⟩ := (QuotientAddGroup.eq_zero_iff (N:=D) (x-y)).mp qz
    have ed : doubleMap x=doubleMap y := congrArg Subtype.val e
    have hh : doubleMap (doubleMap z)=0 := by rw [hz,map_sub,ed,sub_self]
    exact sub_eq_zero.mp (hz.symm.trans (noFour z hh))
  have qr (z:G):rowMap (z+z)=0 := (QuotientAddGroup.eq_zero_iff (N:=D) _).mpr ⟨z,rfl⟩
  apply supportedDirection hS P hq a b r s
  · intro i j h; exact ha (both ((ra i j).mp (congrArg Prod.fst h)) (congrArg Prod.snd h))
  · intro i j h; exact hb (both ((rb i j).mp (congrArg Prod.fst h)) (congrArg Prod.snd h))
  · intro i j u v eq
    apply (ra i j).mpr
    have hh:=congrArg (rowMap (G:=G)) eq
    simpa only [map_add (f:=rowMap (G:=G)) (a i),map_add (f:=rowMap (G:=G)) (a j),qr,add_zero] using hh
  · exact mon
  · exact dom

theorem intrinsicComparable (hS:OddPart.FiniteOddSnevily)
    (noFour : ∀ x:G,(x+x)+(x+x)=0 → x+x=0)
    (a b:I→G) (ha:Function.Injective a) (hb:Function.Injective b) (r s:I→Fin k)
    (ra:∀ i j, r i=r j ↔ rowMap (a i)=rowMap (a j))
    (rb:∀ i j, s i=s j ↔ rowMap (b i)=rowMap (b j))
    (rm:Antitone (sums r)) (sm:Antitone (sums s))
    (dom:Dom (sums s) (sums r) ∨ Dom (sums r) (sums s)) : EitherMatch a b := by
  rcases dom with ab|ba
  · exact Or.inl (intrinsicDirection hS noFour a b ha hb r s ra rb rm ab)
  · exact Or.inr (Binary.reverse_match _ _ (intrinsicDirection hS noFour b a hb ha s r rb ra sm ba))
#print axioms supportedDirection
#print axioms intrinsicComparable
end
end Sun34.Quota
