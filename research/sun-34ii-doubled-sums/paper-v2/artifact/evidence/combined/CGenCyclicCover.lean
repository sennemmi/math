import CGenCrossModel
import Mathlib.Data.ZMod.Basic

namespace Sun34.PaperC.Transfer
open Function
private def raw (m : ℕ) : ℤ →+ ZMod (2*m) where
  toFun z := 2*(z : ZMod (2*m))
  map_zero' := by simp
  map_add' := by simp [mul_add]

private theorem raw_zero (m : ℕ) : raw m m = 0 := by
  change 2*((m:ℤ) : ZMod (2*m)) = 0
  rw [Int.cast_natCast]
  exact_mod_cast (ZMod.natCast_self (2*m))

def evenHom (m : ℕ) : ZMod m →+ ZMod (2*m) :=
  ZMod.lift m ⟨raw m,raw_zero m⟩

private theorem even_nat (m k : ℕ) :
    evenHom m (k : ZMod m) = ((2*k:ℕ) : ZMod (2*m)) := by
  have e := ZMod.lift_castAddHom m (⟨raw m,raw_zero m⟩ : {f : ℤ →+ ZMod (2*m) // f m=0}) (k:ℤ)
  simpa [evenHom,raw] using e

theorem even_val (m : ℕ) [NeZero m] (x : ZMod m) :
    evenHom m x = ((2*x.val:ℕ) : ZMod (2*m)) := by
  simpa using even_nat m x.val

theorem even_injective (m : ℕ) [NeZero m] : Injective (evenHom m) := by
  intro x y eq
  rw [even_val,even_val] at eq
  have xx : 2*x.val < 2*m := by have := x.val_lt; omega
  have yy : 2*y.val < 2*m := by have := y.val_lt; omega
  have e := congrArg ZMod.val eq
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt xx,Nat.mod_eq_of_lt yy] at e
  exact ZMod.val_injective m (by omega)

/-- Explicit cover for every finite cyclic model, including moduli 4,6,8. -/
def cyclicCover (m : ℕ) [NeZero m] : Cover (ZMod m) (ZMod (2*m)) where
  e := evenHom m
  inj := even_injective m
  half x := (x.val : ZMod (2*m))
  double_half x := by rw [even_val]; simp [two_mul]

/-- Taking any coordinatewise product again provides a cover; in particular
(Fin 3 → ZMod 2) embeds as doubled coordinates of (Fin 3 → ZMod 4). -/
def productCover {H Ω : Type*} [AddCommGroup H] [AddCommGroup Ω]
    (I : Type*) (C : Cover H Ω) : Cover (I → H) (I → Ω) where
  e := {toFun := fun f i => C.e (f i)
        map_zero' := by ext; simp
        map_add' := by intro a b; ext; simp}
  inj := by intro f g e; funext i; exact C.inj (congrFun e i)
  half := fun f i => C.half (f i)
  double_half := by intro x; funext i; exact C.double_half _

#print axioms even_injective
#print axioms cyclicCover
#print axioms productCover
end Sun34.PaperC.Transfer
