import SixMultisetShards
import EightMultisetNormalize
import SixP11Prefix1
import SixP11Prefix2
import SixP11Prefix3
import SixP11Prefix4
import SixP11Prefix5
import SixP11Prefix6
import SixP11Prefix7
import SixP11Prefix8
import SixP11Prefix9
import SixP11Prefix10

namespace SunDistinctPowers.EightLocal

theorem six_multiset_11_certificate :
    checkTails 11 5 1 [1] (normalizedMatchingCheck 6 11) = true := by
  apply six_check_of_two_prefixes
  intro a b ha hab
  fin_cases a
  · exact (by decide : ¬ (1 : ℕ) ≤ 0) ha |>.elim
  · exact six_p11_prefix_1 b hab
  · exact six_p11_prefix_2 b hab
  · exact six_p11_prefix_3 b hab
  · exact six_p11_prefix_4 b hab
  · exact six_p11_prefix_5 b hab
  · exact six_p11_prefix_6 b hab
  · exact six_p11_prefix_7 b hab
  · exact six_p11_prefix_8 b hab
  · exact six_p11_prefix_9 b hab
  · exact six_p11_prefix_10 b hab

theorem six_match_mod_11 (x : Fin 6 → (ZMod 11)ˣ) :
    ∃ σ : Equiv.Perm (Fin 6), Function.Injective
      (fun i => ((i.val+1 : ℕ) : ZMod 11) * (x (σ i) : ZMod 11)) :=
  match_units_of_complete_check (by decide) (by decide) six_multiset_11_certificate x

#print axioms six_multiset_11_certificate
#print axioms six_match_mod_11
end SunDistinctPowers.EightLocal
