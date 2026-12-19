import SevenEightCoverageBasic
import SevenEightDoubling

namespace SunDistinctPowers.EightLocal
open SimpleGraph R78

private theorem full_r78Bound {m d : ℕ} (hd : 64<d) (hmin : 9<d.minFac)
    (hpp : ¬ PositivePrimePower d) : R78BadDoublingBound m d (r78BaseTwo hmin) := by
  intro x hx inst hn hm
  subst m
  exact SevenEightDoubling.doubled_bad_le hd hmin hpp (r78BaseTwo hmin)
    (r78BaseTwo_val hmin) x hx hn

theorem r78_mixed_failure_is_candidate {m d : ℕ} (hw : m=7 ∨ m=8) (hd : 1<d)
    (hmin : 9<d.minFac) (hpp : ¬ PositivePrimePower d)
    (x : Fin m → (ZMod d)ˣ) (hx : Function.Injective x)
    (hn : ¬ ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun i => residueCell x i (σ i))) :
    d ∈ r78Candidates m :=
  r78_mixed_failure_is_candidate_basic hw hd hmin hpp
    (full_r78Bound (SevenEightDoubling.mod_gt64 hd hmin hpp) hmin hpp) x hx hn

theorem r78_discharge_table (t : Tab) (Seeds : List (List ℕ))
    (hw : t.m=7 ∨ t.m=8) (hd : 64<t.d) (hmin : 9<t.d.minFac)
    (hpp : ¬ PositivePrimePower t.d)
    (hdata : ∀ r<t.d, CellOK t r)
    (htri : ∀ x∈pos t, ∀ y∈pos t, triAt t Seeds x y = true)
    (hbag : r78_tabBagOK t = true) (hiv : r78_ivOK t = true)
    (hcert : ∀ (B : Finset Nat), B.card=t.m → (∀ b∈B,b<t.d) →
       2*(t.m*(t.m-1)) ≤ directedScore (r78_valPair t) B+2*r78_correction t.m →
       ∀ A∈Seeds, A.toFinset ⊆ B → False) :
    ConsecutiveUnitMatching t.d t.m :=
  r78_discharge_table_basic t Seeds hw hd hmin hpp hdata htri hbag hiv hcert (full_r78Bound hd hmin hpp)

#print axioms r78_mixed_failure_is_candidate
#print axioms r78_discharge_table
end SunDistinctPowers.EightLocal
