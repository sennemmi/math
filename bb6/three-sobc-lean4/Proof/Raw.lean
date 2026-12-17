import Main
import Tape

/- Final audited claims: the actual machine text appears in every theorem.
   Arbitrary precision time, ordinary ℤ coordinates, initially all zeroes.
   Active states are numbered 0..5; entering state 6 means halting. -/
namespace BB.Spec

theorem bb6_59 : ∀ n : Nat,
    (after "1RB---_0RC0LA_1LD0RB_1LE0RF_1LF1LC_1LB0LD" n).state < 6 :=
  transfer .r59 row59

theorem bb6_73 : ∀ n : Nat,
    (after "1RB0LE_1RC0LD_1RD1RA_1RE0RB_0LA0RF_1LE---" n).state < 6 :=
  transfer .r73 row73

theorem bb6_348 : ∀ n : Nat,
    (after "1RB0LC_1RC1RE_1RD0RA_0LE0RF_1RA0LD_1LD---" n).state < 6 :=
  transfer .r348 row348

#print axioms bb6_59
#print axioms bb6_73
#print axioms bb6_348
end BB.Spec

