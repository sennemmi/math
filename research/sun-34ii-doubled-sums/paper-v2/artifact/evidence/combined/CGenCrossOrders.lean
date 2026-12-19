import CGenCrossCases
namespace Sun34.PaperC.Transfer
open Function
noncomputable section
private def multRaw (a k : ℕ) : ℤ →+ ZMod (k*a) where
  toFun z := (k : ZMod (k*a))*(z : ZMod (k*a))
  map_zero' := by simp
  map_add' := by simp [mul_add]

private theorem zeroMult (a k : ℕ) : multRaw a k a=0 := by
  change (k:ZMod (k*a))*((a:ℤ):ZMod (k*a))=0
  rw [Int.cast_natCast,←Nat.cast_mul]
  exact ZMod.natCast_self _

def multHom (a k : ℕ) : ZMod a →+ ZMod (k*a) :=
  ZMod.lift a ⟨multRaw a k,zeroMult a k⟩

theorem multNat (a k j : ℕ) : multHom a k (j:ZMod a) = ((k*j:ℕ):ZMod (k*a)) := by
  have e:=ZMod.lift_castAddHom a (⟨multRaw a k,zeroMult a k⟩ : {f : ℤ →+ ZMod (k*a) // f a=0}) (j:ℤ)
  simpa [multRaw,multHom] using e

theorem multInjective (a k : ℕ) [NeZero a] (hk : k>0) : Injective (multHom a k) := by
  intro x y eq
  have h₁ : multHom a k x=((k*x.val:ℕ):ZMod (k*a)) := by simpa using multNat a k x.val
  have h₂ : multHom a k y=((k*y.val:ℕ):ZMod (k*a)) := by simpa using multNat a k y.val
  rw [h₁,h₂] at eq
  have e:=congrArg ZMod.val eq
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt hk),
    Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left y.val_lt hk)] at e
  exact ZMod.val_injective a ((Nat.mul_right_inj hk.ne').mp e)

theorem embed_divisor {a m : ℕ} [NeZero a] [NeZero m] (div : a∣m) :
    ∃ e : ZMod a →+ ZMod m, Injective e := by
  obtain ⟨k,hk⟩:=div
  rw [Nat.mul_comm] at hk
  have pos : k>0 := by
    apply Nat.pos_of_ne_zero
    intro h
    apply NeZero.ne m
    simpa [h] using hk
  subst m
  exact ⟨multHom a k,multInjective a k pos⟩

theorem embed_order_dvd {G : Type*} [AddCommGroup G] (K : AddSubgroup G) [Fintype K] [IsAddCyclic K]
    (m : ℕ) [NeZero m] (h : Nat.card K ∣ m) :
    ∃ e : K →+ ZMod m, Injective e := by
  have pos : 0<Nat.card K := Nat.card_pos
  letI : NeZero (Nat.card K) := ⟨pos.ne'⟩
  obtain ⟨f,fi⟩:=embed_divisor h
  let e : ZMod (Nat.card K) ≃+ K := zmodAddCyclicAddEquiv (inferInstance : IsAddCyclic K)
  exact ⟨f.comp e.symm.toAddMonoidHom,fi.comp e.symm.injective⟩

theorem cross_lcm_model {G I : Type*} [AddCommGroup G] [Fintype I]
    (m : ℕ) [NeZero m] (ok : Align m) (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) [Fintype K] [Fintype L] [IsAddCyclic K] [IsAddCyclic L]
    (ord : Nat.lcm (Nat.card K) (Nat.card L) = m)
    (α β : G) (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L)
    (common : CommonInModel I (cyclicCover m)) : EitherMatch a b := by
  obtain ⟨φ,fi⟩ := embed_order_dvd K m (ord ▸ Nat.dvd_lcm_left ..)
  obtain ⟨ψ,si⟩ := embed_order_dvd L m (ord ▸ Nat.dvd_lcm_right ..)
  exact cross_cyclic_model m ok a b ha hb K L α β ak bl φ ψ fi si common

theorem cross_lcm_four {G I : Type*} [AddCommGroup G] [Fintype I]
    (a b : I → G) (ha : Injective a) (hb : Injective b)
    (K L : AddSubgroup G) [Fintype K] [Fintype L] [IsAddCyclic K] [IsAddCyclic L]
    (ord : Nat.lcm (Nat.card K) (Nat.card L) = 4)
    (α β : G) (ak : ∀ i, a i+a i-α∈K) (bl : ∀ j, b j+b j-β∈L) : EitherMatch a b :=
  cross_lcm_model 4 align4 a b ha hb K L ord α β ak bl (common4 I)

#print axioms multInjective
#print axioms embed_order_dvd
#print axioms cross_lcm_model
#print axioms cross_lcm_four
end
end Sun34.PaperC.Transfer
