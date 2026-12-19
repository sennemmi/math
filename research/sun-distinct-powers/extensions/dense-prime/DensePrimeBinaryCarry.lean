import Lean.Elab.Tactic.Omega

/-! Exact binary carry for integer representatives in an even cyclic group. -/

namespace DensePrime.BinaryCarry

/-- Encode a base representative and one high bit. -/
def encode (h x : Nat) (e : Bool) : Nat := x + if e then h else 0

def base (h x y : Nat) : Nat := if h ≤ x + y then x + y - h else x + y

def carry (h x y : Nat) : Bool := decide (h ≤ x + y)

def xor (e f : Bool) : Bool := if e then !f else f

def high (h x y : Nat) (e f : Bool) : Bool := xor (xor e f) (carry h x y)

def overflow (h x y : Nat) (e f : Bool) : Bool :=
  (e && f) || ((e || f) && carry h x y)

theorem encode_lt {h x : Nat} (hx : x < h) (e : Bool) : encode h x e < 2 * h := by
  cases e <;> simp [encode] <;> omega

theorem encode_inj {h x y : Nat} {e f : Bool} (hx : x < h) (hy : y < h)
    (he : encode h x e = encode h y f) : x = y ∧ e = f := by
  cases e <;> cases f <;> simp [encode] at he ⊢ <;> omega

theorem encode_surj {h u : Nat} (hu : u < 2 * h) :
    ∃ x : Nat, ∃ e : Bool, x < h ∧ encode h x e = u := by
  by_cases hsmall : u < h
  · exact ⟨u, false, hsmall, by simp [encode]⟩
  · exact ⟨u - h, true, by omega, by simp [encode] <;> omega⟩

theorem base_lt {h x y : Nat} (hx : x < h) (hy : y < h) : base h x y < h := by
  unfold base
  split <;> omega

theorem encode_add (h x y : Nat) (e f : Bool) :
    encode h x e + encode h y f =
      encode h (base h x y) (high h x y e f) +
        if overflow h x y e f then 2 * h else 0 := by
  cases e <;> cases f <;> by_cases hc : h ≤ x + y <;>
    simp [encode, base, high, xor, carry, overflow, hc] <;> omega

private theorem mod_add_modulus {z m : Nat} (hz : z < m) : (z + m) % m = z := by
  rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hz]

theorem encode_add_mod {h x y : Nat} (hx : x < h) (hy : y < h) (e f : Bool) :
    (encode h x e + encode h y f) % (2 * h) =
      encode h (base h x y) (high h x y e f) := by
  rw [encode_add]
  have hb := encode_lt (base_lt hx hy) (high h x y e f)
  cases ho : overflow h x y e f
  · simpa [ho] using Nat.mod_eq_of_lt hb
  · simpa [ho] using mod_add_modulus hb

#print axioms encode_inj
#print axioms encode_surj
#print axioms encode_add_mod

end DensePrime.BinaryCarry
